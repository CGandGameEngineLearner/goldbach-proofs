module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup002
private theorem s397x0_1 : Sum (candidate 397) 1 192 6991 := checked (by decide +kernel)
private theorem s397x1_2 : Sum (candidate 397) 193 192 (-13445) := checked (by decide +kernel)
private theorem s397x2_3 : Sum (candidate 397) 385 192 (-1183) := checked (by decide +kernel)
private theorem s397x1_3 : Sum (candidate 397) 193 384 (-14628) := join (a:=193) (n:=192) (m:=192) (z:=(-13445)) (w:=(-1183)) s397x1_2 s397x2_3
private theorem s397x0_3 : Sum (candidate 397) 1 576 (-7637) := join (a:=1) (n:=192) (m:=384) (z:=6991) (w:=(-14628)) s397x0_1 s397x1_3
private theorem s397x3_4 : Sum (candidate 397) 577 192 1468 := checked (by decide +kernel)
private theorem s397x4_5 : Sum (candidate 397) 769 192 (-1280) := checked (by decide +kernel)
private theorem s397x3_5 : Sum (candidate 397) 577 384 188 := join (a:=577) (n:=192) (m:=192) (z:=1468) (w:=(-1280)) s397x3_4 s397x4_5
private theorem s397x5_6 : Sum (candidate 397) 961 192 20509 := checked (by decide +kernel)
private theorem s397x6_7 : Sum (candidate 397) 1153 192 (-48791) := checked (by decide +kernel)
private theorem s397x5_7 : Sum (candidate 397) 961 384 (-28282) := join (a:=961) (n:=192) (m:=192) (z:=20509) (w:=(-48791)) s397x5_6 s397x6_7
private theorem s397x3_7 : Sum (candidate 397) 577 768 (-28094) := join (a:=577) (n:=384) (m:=384) (z:=188) (w:=(-28282)) s397x3_5 s397x5_7
private theorem s397x0_7 : Sum (candidate 397) 1 1344 (-35731) := join (a:=1) (n:=576) (m:=768) (z:=(-7637)) (w:=(-28094)) s397x0_3 s397x3_7
private theorem s397x7_8 : Sum (candidate 397) 1345 192 51515 := checked (by decide +kernel)
private theorem s397x8_9 : Sum (candidate 397) 1537 192 (-12204) := checked (by decide +kernel)
private theorem s397x9_10 : Sum (candidate 397) 1729 192 (-12478) := checked (by decide +kernel)
private theorem s397x8_10 : Sum (candidate 397) 1537 384 (-24682) := join (a:=1537) (n:=192) (m:=192) (z:=(-12204)) (w:=(-12478)) s397x8_9 s397x9_10
private theorem s397x7_10 : Sum (candidate 397) 1345 576 26833 := join (a:=1345) (n:=192) (m:=384) (z:=51515) (w:=(-24682)) s397x7_8 s397x8_10
private theorem s397x10_11 : Sum (candidate 397) 1921 192 (-17818) := checked (by decide +kernel)
private theorem s397x11_12 : Sum (candidate 397) 2113 192 4773 := checked (by decide +kernel)
private theorem s397x10_12 : Sum (candidate 397) 1921 384 (-13045) := join (a:=1921) (n:=192) (m:=192) (z:=(-17818)) (w:=4773) s397x10_11 s397x11_12
private theorem s397x12_13 : Sum (candidate 397) 2305 192 46549 := checked (by decide +kernel)
private theorem s397x13_14 : Sum (candidate 397) 2497 24 4432 := checked (by decide +kernel)
private theorem s397x12_14 : Sum (candidate 397) 2305 216 50981 := join (a:=2305) (n:=192) (m:=24) (z:=46549) (w:=4432) s397x12_13 s397x13_14
private theorem s397x10_14 : Sum (candidate 397) 1921 600 37936 := join (a:=1921) (n:=384) (m:=216) (z:=(-13045)) (w:=50981) s397x10_12 s397x12_14
private theorem s397x7_14 : Sum (candidate 397) 1345 1176 64769 := join (a:=1345) (n:=576) (m:=600) (z:=26833) (w:=37936) s397x7_10 s397x10_14
private theorem s397x0_14 : Sum (candidate 397) 1 2520 29038 := join (a:=1) (n:=1344) (m:=1176) (z:=(-35731)) (w:=64769) s397x0_7 s397x7_14
private theorem p397x0_1 : Sum (page 397) 0 32 2320477 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p397x1_2 : Sum (page 397) 32 32 (-1869922) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p397x2_3 : Sum (page 397) 64 32 (-2389419) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p397x1_3 : Sum (page 397) 32 64 (-4259341) := join (a:=32) (n:=32) (m:=32) (z:=(-1869922)) (w:=(-2389419)) p397x1_2 p397x2_3
private theorem p397x0_3 : Sum (page 397) 0 96 (-1938864) := join (a:=0) (n:=32) (m:=64) (z:=2320477) (w:=(-4259341)) p397x0_1 p397x1_3
private theorem p397x3_4 : Sum (page 397) 96 32 1694698 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p397x4_5 : Sum (page 397) 128 32 251853 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p397x3_5 : Sum (page 397) 96 64 1946551 := join (a:=96) (n:=32) (m:=32) (z:=1694698) (w:=251853) p397x3_4 p397x4_5
private theorem p397x5_6 : Sum (page 397) 160 32 81623 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p397x6_7 : Sum (page 397) 192 32 (-1103922) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p397x5_7 : Sum (page 397) 160 64 (-1022299) := join (a:=160) (n:=32) (m:=32) (z:=81623) (w:=(-1103922)) p397x5_6 p397x6_7
private theorem p397x3_7 : Sum (page 397) 96 128 924252 := join (a:=96) (n:=64) (m:=64) (z:=1946551) (w:=(-1022299)) p397x3_5 p397x5_7
private theorem p397x0_7 : Sum (page 397) 0 224 (-1014612) := join (a:=0) (n:=96) (m:=128) (z:=(-1938864)) (w:=924252) p397x0_3 p397x3_7
private theorem p397x7_8 : Sum (page 397) 224 32 1218460 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p397x8_9 : Sum (page 397) 256 32 988906 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p397x7_9 : Sum (page 397) 224 64 2207366 := join (a:=224) (n:=32) (m:=32) (z:=1218460) (w:=988906) p397x7_8 p397x8_9
private theorem p397x9_10 : Sum (page 397) 288 32 (-1755548) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p397x10_11 : Sum (page 397) 320 32 (-566286) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p397x9_11 : Sum (page 397) 288 64 (-2321834) := join (a:=288) (n:=32) (m:=32) (z:=(-1755548)) (w:=(-566286)) p397x9_10 p397x10_11
private theorem p397x7_11 : Sum (page 397) 224 128 (-114468) := join (a:=224) (n:=64) (m:=64) (z:=2207366) (w:=(-2321834)) p397x7_9 p397x9_11
private theorem p397x11_12 : Sum (page 397) 352 32 1055103 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p397x12_13 : Sum (page 397) 384 32 806604 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p397x11_13 : Sum (page 397) 352 64 1861707 := join (a:=352) (n:=32) (m:=32) (z:=1055103) (w:=806604) p397x11_12 p397x12_13
private theorem p397x13_14 : Sum (page 397) 416 32 (-25081) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p397x14_15 : Sum (page 397) 448 32 (-560989) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p397x13_15 : Sum (page 397) 416 64 (-586070) := join (a:=416) (n:=32) (m:=32) (z:=(-25081)) (w:=(-560989)) p397x13_14 p397x14_15
private theorem p397x11_15 : Sum (page 397) 352 128 1275637 := join (a:=352) (n:=64) (m:=64) (z:=1861707) (w:=(-586070)) p397x11_13 p397x13_15
private theorem p397x7_15 : Sum (page 397) 224 256 1161169 := join (a:=224) (n:=128) (m:=128) (z:=(-114468)) (w:=1275637) p397x7_11 p397x11_15
private theorem p397x0_15 : Sum (page 397) 0 480 146557 := join (a:=0) (n:=224) (m:=256) (z:=(-1014612)) (w:=1161169) p397x0_7 p397x7_15
private theorem p397x15_16 : Sum (page 397) 480 32 (-714547) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p397x16_17 : Sum (page 397) 512 32 610779 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p397x15_17 : Sum (page 397) 480 64 (-103768) := join (a:=480) (n:=32) (m:=32) (z:=(-714547)) (w:=610779) p397x15_16 p397x16_17
private theorem p397x17_18 : Sum (page 397) 544 32 (-732439) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p397x18_19 : Sum (page 397) 576 32 (-14454) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p397x17_19 : Sum (page 397) 544 64 (-746893) := join (a:=544) (n:=32) (m:=32) (z:=(-732439)) (w:=(-14454)) p397x17_18 p397x18_19
private theorem p397x15_19 : Sum (page 397) 480 128 (-850661) := join (a:=480) (n:=64) (m:=64) (z:=(-103768)) (w:=(-746893)) p397x15_17 p397x17_19
private theorem p397x19_20 : Sum (page 397) 608 32 1223921 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p397x20_21 : Sum (page 397) 640 32 106907 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p397x19_21 : Sum (page 397) 608 64 1330828 := join (a:=608) (n:=32) (m:=32) (z:=1223921) (w:=106907) p397x19_20 p397x20_21
private theorem p397x21_22 : Sum (page 397) 672 32 (-152648) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p397x22_23 : Sum (page 397) 704 32 (-82343) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p397x21_23 : Sum (page 397) 672 64 (-234991) := join (a:=672) (n:=32) (m:=32) (z:=(-152648)) (w:=(-82343)) p397x21_22 p397x22_23
private theorem p397x19_23 : Sum (page 397) 608 128 1095837 := join (a:=608) (n:=64) (m:=64) (z:=1330828) (w:=(-234991)) p397x19_21 p397x21_23
private theorem p397x15_23 : Sum (page 397) 480 256 245176 := join (a:=480) (n:=128) (m:=128) (z:=(-850661)) (w:=1095837) p397x15_19 p397x19_23
private theorem p397x23_24 : Sum (page 397) 736 32 (-251381) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p397x24_25 : Sum (page 397) 768 32 (-356710) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p397x23_25 : Sum (page 397) 736 64 (-608091) := join (a:=736) (n:=32) (m:=32) (z:=(-251381)) (w:=(-356710)) p397x23_24 p397x24_25
private theorem p397x25_26 : Sum (page 397) 800 32 (-255988) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p397x26_27 : Sum (page 397) 832 32 140771 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p397x25_27 : Sum (page 397) 800 64 (-115217) := join (a:=800) (n:=32) (m:=32) (z:=(-255988)) (w:=140771) p397x25_26 p397x26_27
private theorem p397x23_27 : Sum (page 397) 736 128 (-723308) := join (a:=736) (n:=64) (m:=64) (z:=(-608091)) (w:=(-115217)) p397x23_25 p397x25_27
private theorem p397x27_28 : Sum (page 397) 864 32 (-213860) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p397x28_29 : Sum (page 397) 896 32 159507 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p397x27_29 : Sum (page 397) 864 64 (-54353) := join (a:=864) (n:=32) (m:=32) (z:=(-213860)) (w:=159507) p397x27_28 p397x28_29
private theorem p397x29_30 : Sum (page 397) 928 32 736921 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p397x30_31 : Sum (page 397) 960 16 194530 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p397x29_31 : Sum (page 397) 928 48 931451 := join (a:=928) (n:=32) (m:=16) (z:=736921) (w:=194530) p397x29_30 p397x30_31
private theorem p397x27_31 : Sum (page 397) 864 112 877098 := join (a:=864) (n:=64) (m:=48) (z:=(-54353)) (w:=931451) p397x27_29 p397x29_31
private theorem p397x23_31 : Sum (page 397) 736 240 153790 := join (a:=736) (n:=128) (m:=112) (z:=(-723308)) (w:=877098) p397x23_27 p397x27_31
private theorem p397x15_31 : Sum (page 397) 480 496 398966 := join (a:=480) (n:=256) (m:=240) (z:=245176) (w:=153790) p397x15_23 p397x23_31
private theorem p397x0_31 : Sum (page 397) 0 976 545523 := join (a:=0) (n:=480) (m:=496) (z:=146557) (w:=398966) p397x0_15 p397x15_31
private theorem r397 : Mixed 397 398 := rect_one (certify (K:=2520) (blocks:=976) (s:=29038) (t:=545523) (by decide +kernel) s397x0_14 p397x0_31 (by decide +kernel))
private theorem g397 : Mixed 398 401 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s401x0_1 : Sum (candidate 401) 1 192 5091 := checked (by decide +kernel)
private theorem s401x1_2 : Sum (candidate 401) 193 192 (-7087) := checked (by decide +kernel)
private theorem s401x2_3 : Sum (candidate 401) 385 192 (-2006) := checked (by decide +kernel)
private theorem s401x1_3 : Sum (candidate 401) 193 384 (-9093) := join (a:=193) (n:=192) (m:=192) (z:=(-7087)) (w:=(-2006)) s401x1_2 s401x2_3
private theorem s401x0_3 : Sum (candidate 401) 1 576 (-4002) := join (a:=1) (n:=192) (m:=384) (z:=5091) (w:=(-9093)) s401x0_1 s401x1_3
private theorem s401x3_4 : Sum (candidate 401) 577 192 (-6604) := checked (by decide +kernel)
private theorem s401x4_5 : Sum (candidate 401) 769 192 5481 := checked (by decide +kernel)
private theorem s401x5_6 : Sum (candidate 401) 961 192 14230 := checked (by decide +kernel)
private theorem s401x4_6 : Sum (candidate 401) 769 384 19711 := join (a:=769) (n:=192) (m:=192) (z:=5481) (w:=14230) s401x4_5 s401x5_6
private theorem s401x3_6 : Sum (candidate 401) 577 576 13107 := join (a:=577) (n:=192) (m:=384) (z:=(-6604)) (w:=19711) s401x3_4 s401x4_6
private theorem s401x0_6 : Sum (candidate 401) 1 1152 9105 := join (a:=1) (n:=576) (m:=576) (z:=(-4002)) (w:=13107) s401x0_3 s401x3_6
private theorem s401x6_7 : Sum (candidate 401) 1153 192 (-42084) := checked (by decide +kernel)
private theorem s401x7_8 : Sum (candidate 401) 1345 192 50819 := checked (by decide +kernel)
private theorem s401x8_9 : Sum (candidate 401) 1537 192 (-14782) := checked (by decide +kernel)
private theorem s401x7_9 : Sum (candidate 401) 1345 384 36037 := join (a:=1345) (n:=192) (m:=192) (z:=50819) (w:=(-14782)) s401x7_8 s401x8_9
private theorem s401x6_9 : Sum (candidate 401) 1153 576 (-6047) := join (a:=1153) (n:=192) (m:=384) (z:=(-42084)) (w:=36037) s401x6_7 s401x7_9
private theorem s401x9_10 : Sum (candidate 401) 1729 192 (-13705) := checked (by decide +kernel)
private theorem s401x10_11 : Sum (candidate 401) 1921 192 (-18690) := checked (by decide +kernel)
private theorem s401x9_11 : Sum (candidate 401) 1729 384 (-32395) := join (a:=1729) (n:=192) (m:=192) (z:=(-13705)) (w:=(-18690)) s401x9_10 s401x10_11
private theorem s401x11_12 : Sum (candidate 401) 2113 192 13762 := checked (by decide +kernel)
private theorem s401x12_13 : Sum (candidate 401) 2305 191 44520 := checked (by decide +kernel)
private theorem s401x11_13 : Sum (candidate 401) 2113 383 58282 := join (a:=2113) (n:=192) (m:=191) (z:=13762) (w:=44520) s401x11_12 s401x12_13
private theorem s401x9_13 : Sum (candidate 401) 1729 767 25887 := join (a:=1729) (n:=384) (m:=383) (z:=(-32395)) (w:=58282) s401x9_11 s401x11_13
private theorem s401x6_13 : Sum (candidate 401) 1153 1343 19840 := join (a:=1153) (n:=576) (m:=767) (z:=(-6047)) (w:=25887) s401x6_9 s401x9_13
private theorem s401x0_13 : Sum (candidate 401) 1 2495 28945 := join (a:=1) (n:=1152) (m:=1343) (z:=9105) (w:=19840) s401x0_6 s401x6_13
private theorem p401x0_1 : Sum (page 401) 0 32 2297229 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p401x1_2 : Sum (page 401) 32 32 (-1851184) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p401x2_3 : Sum (page 401) 64 32 (-2365526) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p401x1_3 : Sum (page 401) 32 64 (-4216710) := join (a:=32) (n:=32) (m:=32) (z:=(-1851184)) (w:=(-2365526)) p401x1_2 p401x2_3
private theorem p401x0_3 : Sum (page 401) 0 96 (-1919481) := join (a:=0) (n:=32) (m:=64) (z:=2297229) (w:=(-4216710)) p401x0_1 p401x1_3
private theorem p401x3_4 : Sum (page 401) 96 32 1677757 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p401x4_5 : Sum (page 401) 128 32 249342 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p401x3_5 : Sum (page 401) 96 64 1927099 := join (a:=96) (n:=32) (m:=32) (z:=1677757) (w:=249342) p401x3_4 p401x4_5
private theorem p401x5_6 : Sum (page 401) 160 32 80805 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p401x6_7 : Sum (page 401) 192 32 (-1092830) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p401x5_7 : Sum (page 401) 160 64 (-1012025) := join (a:=160) (n:=32) (m:=32) (z:=80805) (w:=(-1092830)) p401x5_6 p401x6_7
private theorem p401x3_7 : Sum (page 401) 96 128 915074 := join (a:=96) (n:=64) (m:=64) (z:=1927099) (w:=(-1012025)) p401x3_5 p401x5_7
private theorem p401x0_7 : Sum (page 401) 0 224 (-1004407) := join (a:=0) (n:=96) (m:=128) (z:=(-1919481)) (w:=915074) p401x0_3 p401x3_7
private theorem p401x7_8 : Sum (page 401) 224 32 1206312 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p401x8_9 : Sum (page 401) 256 32 979029 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p401x7_9 : Sum (page 401) 224 64 2185341 := join (a:=224) (n:=32) (m:=32) (z:=1206312) (w:=979029) p401x7_8 p401x8_9
private theorem p401x9_10 : Sum (page 401) 288 32 (-1737940) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p401x10_11 : Sum (page 401) 320 32 (-560585) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p401x9_11 : Sum (page 401) 288 64 (-2298525) := join (a:=288) (n:=32) (m:=32) (z:=(-1737940)) (w:=(-560585)) p401x9_10 p401x10_11
private theorem p401x7_11 : Sum (page 401) 224 128 (-113184) := join (a:=224) (n:=64) (m:=64) (z:=2185341) (w:=(-2298525)) p401x7_9 p401x9_11
private theorem p401x11_12 : Sum (page 401) 352 32 1044619 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p401x12_13 : Sum (page 401) 384 32 798573 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p401x11_13 : Sum (page 401) 352 64 1843192 := join (a:=352) (n:=32) (m:=32) (z:=1044619) (w:=798573) p401x11_12 p401x12_13
private theorem p401x13_14 : Sum (page 401) 416 32 (-24809) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p401x14_15 : Sum (page 401) 448 32 (-555410) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p401x13_15 : Sum (page 401) 416 64 (-580219) := join (a:=416) (n:=32) (m:=32) (z:=(-24809)) (w:=(-555410)) p401x13_14 p401x14_15
private theorem p401x11_15 : Sum (page 401) 352 128 1262973 := join (a:=352) (n:=64) (m:=64) (z:=1843192) (w:=(-580219)) p401x11_13 p401x13_15
private theorem p401x7_15 : Sum (page 401) 224 256 1149789 := join (a:=224) (n:=128) (m:=128) (z:=(-113184)) (w:=1262973) p401x7_11 p401x11_15
private theorem p401x0_15 : Sum (page 401) 0 480 145382 := join (a:=0) (n:=224) (m:=256) (z:=(-1004407)) (w:=1149789) p401x0_7 p401x7_15
private theorem p401x15_16 : Sum (page 401) 480 32 (-707416) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p401x16_17 : Sum (page 401) 512 32 604610 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p401x15_17 : Sum (page 401) 480 64 (-102806) := join (a:=480) (n:=32) (m:=32) (z:=(-707416)) (w:=604610) p401x15_16 p401x16_17
private theorem p401x17_18 : Sum (page 401) 544 32 (-725103) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p401x18_19 : Sum (page 401) 576 32 (-14346) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p401x17_19 : Sum (page 401) 544 64 (-739449) := join (a:=544) (n:=32) (m:=32) (z:=(-725103)) (w:=(-14346)) p401x17_18 p401x18_19
private theorem p401x15_19 : Sum (page 401) 480 128 (-842255) := join (a:=480) (n:=64) (m:=64) (z:=(-102806)) (w:=(-739449)) p401x15_17 p401x17_19
private theorem p401x19_20 : Sum (page 401) 608 32 1211712 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p401x20_21 : Sum (page 401) 640 32 105830 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p401x19_21 : Sum (page 401) 608 64 1317542 := join (a:=608) (n:=32) (m:=32) (z:=1211712) (w:=105830) p401x19_20 p401x20_21
private theorem p401x21_22 : Sum (page 401) 672 32 (-151121) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p401x22_23 : Sum (page 401) 704 32 (-81563) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p401x21_23 : Sum (page 401) 672 64 (-232684) := join (a:=672) (n:=32) (m:=32) (z:=(-151121)) (w:=(-81563)) p401x21_22 p401x22_23
private theorem p401x19_23 : Sum (page 401) 608 128 1084858 := join (a:=608) (n:=64) (m:=64) (z:=1317542) (w:=(-232684)) p401x19_21 p401x21_23
private theorem p401x15_23 : Sum (page 401) 480 256 242603 := join (a:=480) (n:=128) (m:=128) (z:=(-842255)) (w:=1084858) p401x15_19 p401x19_23
private theorem p401x23_24 : Sum (page 401) 736 32 (-248903) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p401x24_25 : Sum (page 401) 768 32 (-353187) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p401x23_25 : Sum (page 401) 736 64 (-602090) := join (a:=736) (n:=32) (m:=32) (z:=(-248903)) (w:=(-353187)) p401x23_24 p401x24_25
private theorem p401x25_26 : Sum (page 401) 800 32 (-253584) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p401x26_27 : Sum (page 401) 832 32 139325 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p401x25_27 : Sum (page 401) 800 64 (-114259) := join (a:=800) (n:=32) (m:=32) (z:=(-253584)) (w:=139325) p401x25_26 p401x26_27
private theorem p401x23_27 : Sum (page 401) 736 128 (-716349) := join (a:=736) (n:=64) (m:=64) (z:=(-602090)) (w:=(-114259)) p401x23_25 p401x25_27
private theorem p401x27_28 : Sum (page 401) 864 32 (-211706) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p401x28_29 : Sum (page 401) 896 32 157820 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p401x27_29 : Sum (page 401) 864 64 (-53886) := join (a:=864) (n:=32) (m:=32) (z:=(-211706)) (w:=157820) p401x27_28 p401x28_29
private theorem p401x29_30 : Sum (page 401) 928 32 729602 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p401x30_31 : Sum (page 401) 960 16 192564 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p401x29_31 : Sum (page 401) 928 48 922166 := join (a:=928) (n:=32) (m:=16) (z:=729602) (w:=192564) p401x29_30 p401x30_31
private theorem p401x27_31 : Sum (page 401) 864 112 868280 := join (a:=864) (n:=64) (m:=48) (z:=(-53886)) (w:=922166) p401x27_29 p401x29_31
private theorem p401x23_31 : Sum (page 401) 736 240 151931 := join (a:=736) (n:=128) (m:=112) (z:=(-716349)) (w:=868280) p401x23_27 p401x27_31
private theorem p401x15_31 : Sum (page 401) 480 496 394534 := join (a:=480) (n:=256) (m:=240) (z:=242603) (w:=151931) p401x15_23 p401x23_31
private theorem p401x0_31 : Sum (page 401) 0 976 539916 := join (a:=0) (n:=480) (m:=496) (z:=145382) (w:=394534) p401x0_15 p401x15_31
private theorem r401 : Mixed 401 402 := rect_one (certify (K:=2495) (blocks:=976) (s:=28945) (t:=539916) (by decide +kernel) s401x0_13 p401x0_31 (by decide +kernel))
private theorem g401 : Mixed 402 409 := from_sparse (skip_interval (n:=7) (w:=0x201602028101a02) (by decide +kernel))
private theorem s409x0_1 : Sum (candidate 409) 1 192 1305 := checked (by decide +kernel)
private theorem s409x1_2 : Sum (candidate 409) 193 192 1133 := checked (by decide +kernel)
private theorem s409x2_3 : Sum (candidate 409) 385 192 (-3852) := checked (by decide +kernel)
private theorem s409x1_3 : Sum (candidate 409) 193 384 (-2719) := join (a:=193) (n:=192) (m:=192) (z:=1133) (w:=(-3852)) s409x1_2 s409x2_3
private theorem s409x0_3 : Sum (candidate 409) 1 576 (-1414) := join (a:=1) (n:=192) (m:=384) (z:=1305) (w:=(-2719)) s409x0_1 s409x1_3
private theorem s409x3_4 : Sum (candidate 409) 577 192 (-16580) := checked (by decide +kernel)
private theorem s409x4_5 : Sum (candidate 409) 769 192 17930 := checked (by decide +kernel)
private theorem s409x5_6 : Sum (candidate 409) 961 192 (-278) := checked (by decide +kernel)
private theorem s409x4_6 : Sum (candidate 409) 769 384 17652 := join (a:=769) (n:=192) (m:=192) (z:=17930) (w:=(-278)) s409x4_5 s409x5_6
private theorem s409x3_6 : Sum (candidate 409) 577 576 1072 := join (a:=577) (n:=192) (m:=384) (z:=(-16580)) (w:=17652) s409x3_4 s409x4_6
private theorem s409x0_6 : Sum (candidate 409) 1 1152 (-342) := join (a:=1) (n:=576) (m:=576) (z:=(-1414)) (w:=1072) s409x0_3 s409x3_6
private theorem s409x6_7 : Sum (candidate 409) 1153 192 (-23091) := checked (by decide +kernel)
private theorem s409x7_8 : Sum (candidate 409) 1345 192 46073 := checked (by decide +kernel)
private theorem s409x8_9 : Sum (candidate 409) 1537 192 (-20080) := checked (by decide +kernel)
private theorem s409x7_9 : Sum (candidate 409) 1345 384 25993 := join (a:=1345) (n:=192) (m:=192) (z:=46073) (w:=(-20080)) s409x7_8 s409x8_9
private theorem s409x6_9 : Sum (candidate 409) 1153 576 2902 := join (a:=1153) (n:=192) (m:=384) (z:=(-23091)) (w:=25993) s409x6_7 s409x7_9
private theorem s409x9_10 : Sum (candidate 409) 1729 192 (-18667) := checked (by decide +kernel)
private theorem s409x10_11 : Sum (candidate 409) 1921 192 (-13222) := checked (by decide +kernel)
private theorem s409x9_11 : Sum (candidate 409) 1729 384 (-31889) := join (a:=1729) (n:=192) (m:=192) (z:=(-18667)) (w:=(-13222)) s409x9_10 s409x10_11
private theorem s409x11_12 : Sum (candidate 409) 2113 192 30100 := checked (by decide +kernel)
private theorem s409x12_13 : Sum (candidate 409) 2305 142 27526 := checked (by decide +kernel)
private theorem s409x11_13 : Sum (candidate 409) 2113 334 57626 := join (a:=2113) (n:=192) (m:=142) (z:=30100) (w:=27526) s409x11_12 s409x12_13
private theorem s409x9_13 : Sum (candidate 409) 1729 718 25737 := join (a:=1729) (n:=384) (m:=334) (z:=(-31889)) (w:=57626) s409x9_11 s409x11_13
private theorem s409x6_13 : Sum (candidate 409) 1153 1294 28639 := join (a:=1153) (n:=576) (m:=718) (z:=2902) (w:=25737) s409x6_9 s409x9_13
private theorem s409x0_13 : Sum (candidate 409) 1 2446 28297 := join (a:=1) (n:=1152) (m:=1294) (z:=(-342)) (w:=28639) s409x0_6 s409x6_13
private theorem p409x0_1 : Sum (page 409) 0 32 2252368 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p409x1_2 : Sum (page 409) 32 32 (-1815004) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p409x2_3 : Sum (page 409) 64 32 (-2319353) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p409x1_3 : Sum (page 409) 32 64 (-4134357) := join (a:=32) (n:=32) (m:=32) (z:=(-1815004)) (w:=(-2319353)) p409x1_2 p409x2_3
private theorem p409x0_3 : Sum (page 409) 0 96 (-1881989) := join (a:=0) (n:=32) (m:=64) (z:=2252368) (w:=(-4134357)) p409x0_1 p409x1_3
private theorem p409x3_4 : Sum (page 409) 96 32 1644949 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p409x4_5 : Sum (page 409) 128 32 244461 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p409x3_5 : Sum (page 409) 96 64 1889410 := join (a:=96) (n:=32) (m:=32) (z:=1644949) (w:=244461) p409x3_4 p409x4_5
private theorem p409x5_6 : Sum (page 409) 160 32 79273 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p409x6_7 : Sum (page 409) 192 32 (-1071397) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p409x5_7 : Sum (page 409) 160 64 (-992124) := join (a:=160) (n:=32) (m:=32) (z:=79273) (w:=(-1071397)) p409x5_6 p409x6_7
private theorem p409x3_7 : Sum (page 409) 96 128 897286 := join (a:=96) (n:=64) (m:=64) (z:=1889410) (w:=(-992124)) p409x3_5 p409x5_7
private theorem p409x0_7 : Sum (page 409) 0 224 (-984703) := join (a:=0) (n:=96) (m:=128) (z:=(-1881989)) (w:=897286) p409x0_3 p409x3_7
private theorem p409x7_8 : Sum (page 409) 224 32 1182716 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p409x8_9 : Sum (page 409) 256 32 959912 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p409x7_9 : Sum (page 409) 224 64 2142628 := join (a:=224) (n:=32) (m:=32) (z:=1182716) (w:=959912) p409x7_8 p409x8_9
private theorem p409x9_10 : Sum (page 409) 288 32 (-1703982) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p409x10_11 : Sum (page 409) 320 32 (-549704) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p409x9_11 : Sum (page 409) 288 64 (-2253686) := join (a:=288) (n:=32) (m:=32) (z:=(-1703982)) (w:=(-549704)) p409x9_10 p409x10_11
private theorem p409x7_11 : Sum (page 409) 224 128 (-111058) := join (a:=224) (n:=64) (m:=64) (z:=2142628) (w:=(-2253686)) p409x7_9 p409x9_11
private theorem p409x11_12 : Sum (page 409) 352 32 1024122 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p409x12_13 : Sum (page 409) 384 32 782923 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p409x11_13 : Sum (page 409) 352 64 1807045 := join (a:=352) (n:=32) (m:=32) (z:=1024122) (w:=782923) p409x11_12 p409x12_13
private theorem p409x13_14 : Sum (page 409) 416 32 (-24404) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p409x14_15 : Sum (page 409) 448 32 (-544498) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p409x13_15 : Sum (page 409) 416 64 (-568902) := join (a:=416) (n:=32) (m:=32) (z:=(-24404)) (w:=(-544498)) p409x13_14 p409x14_15
private theorem p409x11_15 : Sum (page 409) 352 128 1238143 := join (a:=352) (n:=64) (m:=64) (z:=1807045) (w:=(-568902)) p409x11_13 p409x13_15
private theorem p409x7_15 : Sum (page 409) 224 256 1127085 := join (a:=224) (n:=128) (m:=128) (z:=(-111058)) (w:=1238143) p409x7_11 p409x11_15
private theorem p409x0_15 : Sum (page 409) 0 480 142382 := join (a:=0) (n:=224) (m:=256) (z:=(-984703)) (w:=1127085) p409x0_7 p409x7_15
private theorem p409x15_16 : Sum (page 409) 480 32 (-693645) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p409x16_17 : Sum (page 409) 512 32 592836 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p409x15_17 : Sum (page 409) 480 64 (-100809) := join (a:=480) (n:=32) (m:=32) (z:=(-693645)) (w:=592836) p409x15_16 p409x16_17
private theorem p409x17_18 : Sum (page 409) 544 32 (-710930) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p409x18_19 : Sum (page 409) 576 32 (-14084) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p409x17_19 : Sum (page 409) 544 64 (-725014) := join (a:=544) (n:=32) (m:=32) (z:=(-710930)) (w:=(-14084)) p409x17_18 p409x18_19
private theorem p409x15_19 : Sum (page 409) 480 128 (-825823) := join (a:=480) (n:=64) (m:=64) (z:=(-100809)) (w:=(-725014)) p409x15_17 p409x17_19
private theorem p409x19_20 : Sum (page 409) 608 32 1188037 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p409x20_21 : Sum (page 409) 640 32 103789 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p409x19_21 : Sum (page 409) 608 64 1291826 := join (a:=608) (n:=32) (m:=32) (z:=1188037) (w:=103789) p409x19_20 p409x20_21
private theorem p409x21_22 : Sum (page 409) 672 32 (-148192) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p409x22_23 : Sum (page 409) 704 32 (-80001) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p409x21_23 : Sum (page 409) 672 64 (-228193) := join (a:=672) (n:=32) (m:=32) (z:=(-148192)) (w:=(-80001)) p409x21_22 p409x22_23
private theorem p409x19_23 : Sum (page 409) 608 128 1063633 := join (a:=608) (n:=64) (m:=64) (z:=1291826) (w:=(-228193)) p409x19_21 p409x21_23
private theorem p409x15_23 : Sum (page 409) 480 256 237810 := join (a:=480) (n:=128) (m:=128) (z:=(-825823)) (w:=1063633) p409x15_19 p409x19_23
private theorem p409x23_24 : Sum (page 409) 736 32 (-244000) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p409x24_25 : Sum (page 409) 768 32 (-346311) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p409x23_25 : Sum (page 409) 736 64 (-590311) := join (a:=736) (n:=32) (m:=32) (z:=(-244000)) (w:=(-346311)) p409x23_24 p409x24_25
private theorem p409x25_26 : Sum (page 409) 800 32 (-248540) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p409x26_27 : Sum (page 409) 832 32 136610 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p409x25_27 : Sum (page 409) 800 64 (-111930) := join (a:=800) (n:=32) (m:=32) (z:=(-248540)) (w:=136610) p409x25_26 p409x26_27
private theorem p409x23_27 : Sum (page 409) 736 128 (-702241) := join (a:=736) (n:=64) (m:=64) (z:=(-590311)) (w:=(-111930)) p409x23_25 p409x25_27
private theorem p409x27_28 : Sum (page 409) 864 32 (-207566) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p409x28_29 : Sum (page 409) 896 32 154790 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p409x27_29 : Sum (page 409) 864 64 (-52776) := join (a:=864) (n:=32) (m:=32) (z:=(-207566)) (w:=154790) p409x27_28 p409x28_29
private theorem p409x29_30 : Sum (page 409) 928 32 715339 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p409x30_31 : Sum (page 409) 960 16 188878 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p409x29_31 : Sum (page 409) 928 48 904217 := join (a:=928) (n:=32) (m:=16) (z:=715339) (w:=188878) p409x29_30 p409x30_31
private theorem p409x27_31 : Sum (page 409) 864 112 851441 := join (a:=864) (n:=64) (m:=48) (z:=(-52776)) (w:=904217) p409x27_29 p409x29_31
private theorem p409x23_31 : Sum (page 409) 736 240 149200 := join (a:=736) (n:=128) (m:=112) (z:=(-702241)) (w:=851441) p409x23_27 p409x27_31
private theorem p409x15_31 : Sum (page 409) 480 496 387010 := join (a:=480) (n:=256) (m:=240) (z:=237810) (w:=149200) p409x15_23 p409x23_31
private theorem p409x0_31 : Sum (page 409) 0 976 529392 := join (a:=0) (n:=480) (m:=496) (z:=142382) (w:=387010) p409x0_15 p409x15_31
private theorem r409 : Mixed 409 410 := rect_one (certify (K:=2446) (blocks:=976) (s:=28297) (t:=529392) (by decide +kernel) s409x0_13 p409x0_31 (by decide +kernel))
private theorem g409 : Mixed 410 419 := from_sparse (skip_interval (n:=9) (w:=0x2018340a02038100602) (by decide +kernel))
private theorem s419x0_1 : Sum (candidate 419) 1 192 (-3272) := checked (by decide +kernel)
private theorem s419x1_2 : Sum (candidate 419) 193 192 8064 := checked (by decide +kernel)
private theorem s419x2_3 : Sum (candidate 419) 385 192 (-2412) := checked (by decide +kernel)
private theorem s419x1_3 : Sum (candidate 419) 193 384 5652 := join (a:=193) (n:=192) (m:=192) (z:=8064) (w:=(-2412)) s419x1_2 s419x2_3
private theorem s419x0_3 : Sum (candidate 419) 1 576 2380 := join (a:=1) (n:=192) (m:=384) (z:=(-3272)) (w:=5652) s419x0_1 s419x1_3
private theorem s419x3_4 : Sum (candidate 419) 577 192 (-20943) := checked (by decide +kernel)
private theorem s419x4_5 : Sum (candidate 419) 769 192 26216 := checked (by decide +kernel)
private theorem s419x5_6 : Sum (candidate 419) 961 192 (-18479) := checked (by decide +kernel)
private theorem s419x4_6 : Sum (candidate 419) 769 384 7737 := join (a:=769) (n:=192) (m:=192) (z:=26216) (w:=(-18479)) s419x4_5 s419x5_6
private theorem s419x3_6 : Sum (candidate 419) 577 576 (-13206) := join (a:=577) (n:=192) (m:=384) (z:=(-20943)) (w:=7737) s419x3_4 s419x4_6
private theorem s419x0_6 : Sum (candidate 419) 1 1152 (-10826) := join (a:=1) (n:=576) (m:=576) (z:=2380) (w:=(-13206)) s419x0_3 s419x3_6
private theorem s419x6_7 : Sum (candidate 419) 1153 192 1796 := checked (by decide +kernel)
private theorem s419x7_8 : Sum (candidate 419) 1345 192 31586 := checked (by decide +kernel)
private theorem s419x8_9 : Sum (candidate 419) 1537 192 (-25902) := checked (by decide +kernel)
private theorem s419x7_9 : Sum (candidate 419) 1345 384 5684 := join (a:=1345) (n:=192) (m:=192) (z:=31586) (w:=(-25902)) s419x7_8 s419x8_9
private theorem s419x6_9 : Sum (candidate 419) 1153 576 7480 := join (a:=1153) (n:=192) (m:=384) (z:=1796) (w:=5684) s419x6_7 s419x7_9
private theorem s419x9_10 : Sum (candidate 419) 1729 192 (-16536) := checked (by decide +kernel)
private theorem s419x10_11 : Sum (candidate 419) 1921 192 (-7812) := checked (by decide +kernel)
private theorem s419x9_11 : Sum (candidate 419) 1729 384 (-24348) := join (a:=1729) (n:=192) (m:=192) (z:=(-16536)) (w:=(-7812)) s419x9_10 s419x10_11
private theorem s419x11_12 : Sum (candidate 419) 2113 192 43825 := checked (by decide +kernel)
private theorem s419x12_13 : Sum (candidate 419) 2305 84 11224 := checked (by decide +kernel)
private theorem s419x11_13 : Sum (candidate 419) 2113 276 55049 := join (a:=2113) (n:=192) (m:=84) (z:=43825) (w:=11224) s419x11_12 s419x12_13
private theorem s419x9_13 : Sum (candidate 419) 1729 660 30701 := join (a:=1729) (n:=384) (m:=276) (z:=(-24348)) (w:=55049) s419x9_11 s419x11_13
private theorem s419x6_13 : Sum (candidate 419) 1153 1236 38181 := join (a:=1153) (n:=576) (m:=660) (z:=7480) (w:=30701) s419x6_9 s419x9_13
private theorem s419x0_13 : Sum (candidate 419) 1 2388 27355 := join (a:=1) (n:=1152) (m:=1236) (z:=(-10826)) (w:=38181) s419x0_6 s419x6_13
private theorem p419x0_1 : Sum (page 419) 0 32 2198625 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p419x1_2 : Sum (page 419) 32 32 (-1771742) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p419x2_3 : Sum (page 419) 64 32 (-2263989) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p419x1_3 : Sum (page 419) 32 64 (-4035731) := join (a:=32) (n:=32) (m:=32) (z:=(-1771742)) (w:=(-2263989)) p419x1_2 p419x2_3
private theorem p419x0_3 : Sum (page 419) 0 96 (-1837106) := join (a:=0) (n:=32) (m:=64) (z:=2198625) (w:=(-4035731)) p419x0_1 p419x1_3
private theorem p419x3_4 : Sum (page 419) 96 32 1605694 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p419x4_5 : Sum (page 419) 128 32 238613 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p419x3_5 : Sum (page 419) 96 64 1844307 := join (a:=96) (n:=32) (m:=32) (z:=1605694) (w:=238613) p419x3_4 p419x4_5
private theorem p419x5_6 : Sum (page 419) 160 32 77396 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p419x6_7 : Sum (page 419) 192 32 (-1045933) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p419x5_7 : Sum (page 419) 160 64 (-968537) := join (a:=160) (n:=32) (m:=32) (z:=77396) (w:=(-1045933)) p419x5_6 p419x6_7
private theorem p419x3_7 : Sum (page 419) 96 128 875770 := join (a:=96) (n:=64) (m:=64) (z:=1844307) (w:=(-968537)) p419x3_5 p419x5_7
private theorem p419x0_7 : Sum (page 419) 0 224 (-961336) := join (a:=0) (n:=96) (m:=128) (z:=(-1837106)) (w:=875770) p419x0_3 p419x3_7
private theorem p419x7_8 : Sum (page 419) 224 32 1154582 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p419x8_9 : Sum (page 419) 256 32 936892 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p419x7_9 : Sum (page 419) 224 64 2091474 := join (a:=224) (n:=32) (m:=32) (z:=1154582) (w:=936892) p419x7_8 p419x8_9
private theorem p419x9_10 : Sum (page 419) 288 32 (-1663235) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p419x10_11 : Sum (page 419) 320 32 (-536504) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p419x9_11 : Sum (page 419) 288 64 (-2199739) := join (a:=288) (n:=32) (m:=32) (z:=(-1663235)) (w:=(-536504)) p419x9_10 p419x10_11
private theorem p419x7_11 : Sum (page 419) 224 128 (-108265) := join (a:=224) (n:=64) (m:=64) (z:=2091474) (w:=(-2199739)) p419x7_9 p419x9_11
private theorem p419x11_12 : Sum (page 419) 352 32 999687 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p419x12_13 : Sum (page 419) 384 32 764227 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p419x11_13 : Sum (page 419) 352 64 1763914 := join (a:=352) (n:=32) (m:=32) (z:=999687) (w:=764227) p419x11_12 p419x12_13
private theorem p419x13_14 : Sum (page 419) 416 32 (-23736) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p419x14_15 : Sum (page 419) 448 32 (-531550) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p419x13_15 : Sum (page 419) 416 64 (-555286) := join (a:=416) (n:=32) (m:=32) (z:=(-23736)) (w:=(-531550)) p419x13_14 p419x14_15
private theorem p419x11_15 : Sum (page 419) 352 128 1208628 := join (a:=352) (n:=64) (m:=64) (z:=1763914) (w:=(-555286)) p419x11_13 p419x13_15
private theorem p419x7_15 : Sum (page 419) 224 256 1100363 := join (a:=224) (n:=128) (m:=128) (z:=(-108265)) (w:=1208628) p419x7_11 p419x11_15
private theorem p419x0_15 : Sum (page 419) 0 480 139027 := join (a:=0) (n:=224) (m:=256) (z:=(-961336)) (w:=1100363) p419x0_7 p419x7_15
private theorem p419x15_16 : Sum (page 419) 480 32 (-677071) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p419x16_17 : Sum (page 419) 512 32 578741 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p419x15_17 : Sum (page 419) 480 64 (-98330) := join (a:=480) (n:=32) (m:=32) (z:=(-677071)) (w:=578741) p419x15_16 p419x16_17
private theorem p419x17_18 : Sum (page 419) 544 32 (-693865) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p419x18_19 : Sum (page 419) 576 32 (-13650) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p419x17_19 : Sum (page 419) 544 64 (-707515) := join (a:=544) (n:=32) (m:=32) (z:=(-693865)) (w:=(-13650)) p419x17_18 p419x18_19
private theorem p419x15_19 : Sum (page 419) 480 128 (-805845) := join (a:=480) (n:=64) (m:=64) (z:=(-98330)) (w:=(-707515)) p419x15_17 p419x17_19
private theorem p419x19_20 : Sum (page 419) 608 32 1159687 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p419x20_21 : Sum (page 419) 640 32 101362 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p419x19_21 : Sum (page 419) 608 64 1261049 := join (a:=608) (n:=32) (m:=32) (z:=1159687) (w:=101362) p419x19_20 p419x20_21
private theorem p419x21_22 : Sum (page 419) 672 32 (-144651) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p419x22_23 : Sum (page 419) 704 32 (-78019) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p419x21_23 : Sum (page 419) 672 64 (-222670) := join (a:=672) (n:=32) (m:=32) (z:=(-144651)) (w:=(-78019)) p419x21_22 p419x22_23
private theorem p419x19_23 : Sum (page 419) 608 128 1038379 := join (a:=608) (n:=64) (m:=64) (z:=1261049) (w:=(-222670)) p419x19_21 p419x21_23
private theorem p419x15_23 : Sum (page 419) 480 256 232534 := join (a:=480) (n:=128) (m:=128) (z:=(-805845)) (w:=1038379) p419x15_19 p419x19_23
private theorem p419x23_24 : Sum (page 419) 736 32 (-238209) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p419x24_25 : Sum (page 419) 768 32 (-338012) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p419x23_25 : Sum (page 419) 736 64 (-576221) := join (a:=736) (n:=32) (m:=32) (z:=(-238209)) (w:=(-338012)) p419x23_24 p419x24_25
private theorem p419x25_26 : Sum (page 419) 800 32 (-242563) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p419x26_27 : Sum (page 419) 832 32 133374 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p419x25_27 : Sum (page 419) 800 64 (-109189) := join (a:=800) (n:=32) (m:=32) (z:=(-242563)) (w:=133374) p419x25_26 p419x26_27
private theorem p419x23_27 : Sum (page 419) 736 128 (-685410) := join (a:=736) (n:=64) (m:=64) (z:=(-576221)) (w:=(-109189)) p419x23_25 p419x25_27
private theorem p419x27_28 : Sum (page 419) 864 32 (-202650) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p419x28_29 : Sum (page 419) 896 32 151106 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p419x27_29 : Sum (page 419) 864 64 (-51544) := join (a:=864) (n:=32) (m:=32) (z:=(-202650)) (w:=151106) p419x27_28 p419x28_29
private theorem p419x29_30 : Sum (page 419) 928 32 698202 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p419x30_31 : Sum (page 419) 960 16 184301 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p419x29_31 : Sum (page 419) 928 48 882503 := join (a:=928) (n:=32) (m:=16) (z:=698202) (w:=184301) p419x29_30 p419x30_31
private theorem p419x27_31 : Sum (page 419) 864 112 830959 := join (a:=864) (n:=64) (m:=48) (z:=(-51544)) (w:=882503) p419x27_29 p419x29_31
private theorem p419x23_31 : Sum (page 419) 736 240 145549 := join (a:=736) (n:=128) (m:=112) (z:=(-685410)) (w:=830959) p419x23_27 p419x27_31
private theorem p419x15_31 : Sum (page 419) 480 496 378083 := join (a:=480) (n:=256) (m:=240) (z:=232534) (w:=145549) p419x15_23 p419x23_31
private theorem p419x0_31 : Sum (page 419) 0 976 517110 := join (a:=0) (n:=480) (m:=496) (z:=139027) (w:=378083) p419x0_15 p419x15_31
private theorem r419 : Mixed 419 420 := rect_one (certify (K:=2388) (blocks:=976) (s:=27355) (t:=517110) (by decide +kernel) s419x0_13 p419x0_31 (by decide +kernel))
private theorem g419 : Mixed 420 421 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s421x0_1 : Sum (candidate 421) 1 192 (-3549) := checked (by decide +kernel)
private theorem s421x1_2 : Sum (candidate 421) 193 192 9425 := checked (by decide +kernel)
private theorem s421x2_3 : Sum (candidate 421) 385 192 (-2535) := checked (by decide +kernel)
private theorem s421x1_3 : Sum (candidate 421) 193 384 6890 := join (a:=193) (n:=192) (m:=192) (z:=9425) (w:=(-2535)) s421x1_2 s421x2_3
private theorem s421x0_3 : Sum (candidate 421) 1 576 3341 := join (a:=1) (n:=192) (m:=384) (z:=(-3549)) (w:=6890) s421x0_1 s421x1_3
private theorem s421x3_4 : Sum (candidate 421) 577 192 (-20763) := checked (by decide +kernel)
private theorem s421x4_5 : Sum (candidate 421) 769 192 26915 := checked (by decide +kernel)
private theorem s421x5_6 : Sum (candidate 421) 961 192 (-21590) := checked (by decide +kernel)
private theorem s421x4_6 : Sum (candidate 421) 769 384 5325 := join (a:=769) (n:=192) (m:=192) (z:=26915) (w:=(-21590)) s421x4_5 s421x5_6
private theorem s421x3_6 : Sum (candidate 421) 577 576 (-15438) := join (a:=577) (n:=192) (m:=384) (z:=(-20763)) (w:=5325) s421x3_4 s421x4_6
private theorem s421x0_6 : Sum (candidate 421) 1 1152 (-12097) := join (a:=1) (n:=576) (m:=576) (z:=3341) (w:=(-15438)) s421x0_3 s421x3_6
private theorem s421x6_7 : Sum (candidate 421) 1153 192 6191 := checked (by decide +kernel)
private theorem s421x7_8 : Sum (candidate 421) 1345 192 27708 := checked (by decide +kernel)
private theorem s421x8_9 : Sum (candidate 421) 1537 192 (-25654) := checked (by decide +kernel)
private theorem s421x7_9 : Sum (candidate 421) 1345 384 2054 := join (a:=1345) (n:=192) (m:=192) (z:=27708) (w:=(-25654)) s421x7_8 s421x8_9
private theorem s421x6_9 : Sum (candidate 421) 1153 576 8245 := join (a:=1153) (n:=192) (m:=384) (z:=6191) (w:=2054) s421x6_7 s421x7_9
private theorem s421x9_10 : Sum (candidate 421) 1729 192 (-15447) := checked (by decide +kernel)
private theorem s421x10_11 : Sum (candidate 421) 1921 192 (-7646) := checked (by decide +kernel)
private theorem s421x9_11 : Sum (candidate 421) 1729 384 (-23093) := join (a:=1729) (n:=192) (m:=192) (z:=(-15447)) (w:=(-7646)) s421x9_10 s421x10_11
private theorem s421x11_12 : Sum (candidate 421) 2113 192 44480 := checked (by decide +kernel)
private theorem s421x12_13 : Sum (candidate 421) 2305 72 9749 := checked (by decide +kernel)
private theorem s421x11_13 : Sum (candidate 421) 2113 264 54229 := join (a:=2113) (n:=192) (m:=72) (z:=44480) (w:=9749) s421x11_12 s421x12_13
private theorem s421x9_13 : Sum (candidate 421) 1729 648 31136 := join (a:=1729) (n:=384) (m:=264) (z:=(-23093)) (w:=54229) s421x9_11 s421x11_13
private theorem s421x6_13 : Sum (candidate 421) 1153 1224 39381 := join (a:=1153) (n:=576) (m:=648) (z:=8245) (w:=31136) s421x6_9 s421x9_13
private theorem s421x0_13 : Sum (candidate 421) 1 2376 27284 := join (a:=1) (n:=1152) (m:=1224) (z:=(-12097)) (w:=39381) s421x0_6 s421x6_13
private theorem p421x0_1 : Sum (page 421) 0 32 2188148 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p421x1_2 : Sum (page 421) 32 32 (-1763277) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p421x2_3 : Sum (page 421) 64 32 (-2253185) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p421x1_3 : Sum (page 421) 32 64 (-4016462) := join (a:=32) (n:=32) (m:=32) (z:=(-1763277)) (w:=(-2253185)) p421x1_2 p421x2_3
private theorem p421x0_3 : Sum (page 421) 0 96 (-1828314) := join (a:=0) (n:=32) (m:=64) (z:=2188148) (w:=(-4016462)) p421x0_1 p421x1_3
private theorem p421x3_4 : Sum (page 421) 96 32 1598046 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p421x4_5 : Sum (page 421) 128 32 237497 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p421x3_5 : Sum (page 421) 96 64 1835543 := join (a:=96) (n:=32) (m:=32) (z:=1598046) (w:=237497) p421x3_4 p421x4_5
private theorem p421x5_6 : Sum (page 421) 160 32 76945 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p421x6_7 : Sum (page 421) 192 32 (-1040951) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p421x5_7 : Sum (page 421) 160 64 (-964006) := join (a:=160) (n:=32) (m:=32) (z:=76945) (w:=(-1040951)) p421x5_6 p421x6_7
private theorem p421x3_7 : Sum (page 421) 96 128 871537 := join (a:=96) (n:=64) (m:=64) (z:=1835543) (w:=(-964006)) p421x3_5 p421x5_7
private theorem p421x0_7 : Sum (page 421) 0 224 (-956777) := join (a:=0) (n:=96) (m:=128) (z:=(-1828314)) (w:=871537) p421x0_3 p421x3_7
private theorem p421x7_8 : Sum (page 421) 224 32 1149031 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p421x8_9 : Sum (page 421) 256 32 932478 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p421x7_9 : Sum (page 421) 224 64 2081509 := join (a:=224) (n:=32) (m:=32) (z:=1149031) (w:=932478) p421x7_8 p421x8_9
private theorem p421x9_10 : Sum (page 421) 288 32 (-1655450) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p421x10_11 : Sum (page 421) 320 32 (-534042) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p421x9_11 : Sum (page 421) 288 64 (-2189492) := join (a:=288) (n:=32) (m:=32) (z:=(-1655450)) (w:=(-534042)) p421x9_10 p421x10_11
private theorem p421x7_11 : Sum (page 421) 224 128 (-107983) := join (a:=224) (n:=64) (m:=64) (z:=2081509) (w:=(-2189492)) p421x7_9 p421x9_11
private theorem p421x11_12 : Sum (page 421) 352 32 994952 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p421x12_13 : Sum (page 421) 384 32 760700 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p421x11_13 : Sum (page 421) 352 64 1755652 := join (a:=352) (n:=32) (m:=32) (z:=994952) (w:=760700) p421x11_12 p421x12_13
private theorem p421x13_14 : Sum (page 421) 416 32 (-23662) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p421x14_15 : Sum (page 421) 448 32 (-529015) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p421x13_15 : Sum (page 421) 416 64 (-552677) := join (a:=416) (n:=32) (m:=32) (z:=(-23662)) (w:=(-529015)) p421x13_14 p421x14_15
private theorem p421x11_15 : Sum (page 421) 352 128 1202975 := join (a:=352) (n:=64) (m:=64) (z:=1755652) (w:=(-552677)) p421x11_13 p421x13_15
private theorem p421x7_15 : Sum (page 421) 224 256 1094992 := join (a:=224) (n:=128) (m:=128) (z:=(-107983)) (w:=1202975) p421x7_11 p421x11_15
private theorem p421x0_15 : Sum (page 421) 0 480 138215 := join (a:=0) (n:=224) (m:=256) (z:=(-956777)) (w:=1094992) p421x0_7 p421x7_15
private theorem p421x15_16 : Sum (page 421) 480 32 (-673853) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p421x16_17 : Sum (page 421) 512 32 575950 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p421x15_17 : Sum (page 421) 480 64 (-97903) := join (a:=480) (n:=32) (m:=32) (z:=(-673853)) (w:=575950) p421x15_16 p421x16_17
private theorem p421x17_18 : Sum (page 421) 544 32 (-690679) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p421x18_19 : Sum (page 421) 576 32 (-13589) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p421x17_19 : Sum (page 421) 544 64 (-704268) := join (a:=544) (n:=32) (m:=32) (z:=(-690679)) (w:=(-13589)) p421x17_18 p421x18_19
private theorem p421x15_19 : Sum (page 421) 480 128 (-802171) := join (a:=480) (n:=64) (m:=64) (z:=(-97903)) (w:=(-704268)) p421x15_17 p421x17_19
private theorem p421x19_20 : Sum (page 421) 608 32 1154144 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p421x20_21 : Sum (page 421) 640 32 100834 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p421x19_21 : Sum (page 421) 608 64 1254978 := join (a:=608) (n:=32) (m:=32) (z:=1154144) (w:=100834) p421x19_20 p421x20_21
private theorem p421x21_22 : Sum (page 421) 672 32 (-143931) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p421x22_23 : Sum (page 421) 704 32 (-77724) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p421x21_23 : Sum (page 421) 672 64 (-221655) := join (a:=672) (n:=32) (m:=32) (z:=(-143931)) (w:=(-77724)) p421x21_22 p421x22_23
private theorem p421x19_23 : Sum (page 421) 608 128 1033323 := join (a:=608) (n:=64) (m:=64) (z:=1254978) (w:=(-221655)) p421x19_21 p421x21_23
private theorem p421x15_23 : Sum (page 421) 480 256 231152 := join (a:=480) (n:=128) (m:=128) (z:=(-802171)) (w:=1033323) p421x15_19 p421x19_23
private theorem p421x23_24 : Sum (page 421) 736 32 (-236988) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p421x24_25 : Sum (page 421) 768 32 (-336418) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p421x23_25 : Sum (page 421) 736 64 (-573406) := join (a:=736) (n:=32) (m:=32) (z:=(-236988)) (w:=(-336418)) p421x23_24 p421x24_25
private theorem p421x25_26 : Sum (page 421) 800 32 (-241469) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p421x26_27 : Sum (page 421) 832 32 132749 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p421x25_27 : Sum (page 421) 800 64 (-108720) := join (a:=800) (n:=32) (m:=32) (z:=(-241469)) (w:=132749) p421x25_26 p421x26_27
private theorem p421x23_27 : Sum (page 421) 736 128 (-682126) := join (a:=736) (n:=64) (m:=64) (z:=(-573406)) (w:=(-108720)) p421x23_25 p421x25_27
private theorem p421x27_28 : Sum (page 421) 864 32 (-201607) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p421x28_29 : Sum (page 421) 896 32 150427 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p421x27_29 : Sum (page 421) 864 64 (-51180) := join (a:=864) (n:=32) (m:=32) (z:=(-201607)) (w:=150427) p421x27_28 p421x28_29
private theorem p421x29_30 : Sum (page 421) 928 32 694933 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p421x30_31 : Sum (page 421) 960 16 183451 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p421x29_31 : Sum (page 421) 928 48 878384 := join (a:=928) (n:=32) (m:=16) (z:=694933) (w:=183451) p421x29_30 p421x30_31
private theorem p421x27_31 : Sum (page 421) 864 112 827204 := join (a:=864) (n:=64) (m:=48) (z:=(-51180)) (w:=878384) p421x27_29 p421x29_31
private theorem p421x23_31 : Sum (page 421) 736 240 145078 := join (a:=736) (n:=128) (m:=112) (z:=(-682126)) (w:=827204) p421x23_27 p421x27_31
private theorem p421x15_31 : Sum (page 421) 480 496 376230 := join (a:=480) (n:=256) (m:=240) (z:=231152) (w:=145078) p421x15_23 p421x23_31
private theorem p421x0_31 : Sum (page 421) 0 976 514445 := join (a:=0) (n:=480) (m:=496) (z:=138215) (w:=376230) p421x0_15 p421x15_31
private theorem r421 : Mixed 421 422 := rect_one (certify (K:=2376) (blocks:=976) (s:=27284) (t:=514445) (by decide +kernel) s421x0_13 p421x0_31 (by decide +kernel))
private theorem g421 : Mixed 422 431 := from_sparse (skip_interval (n:=9) (w:=0x2018100e02088201202) (by decide +kernel))
private theorem s431x0_1 : Sum (candidate 431) 1 192 (-5155) := checked (by decide +kernel)
private theorem s431x1_2 : Sum (candidate 431) 193 192 13000 := checked (by decide +kernel)
private theorem s431x2_3 : Sum (candidate 431) 385 192 (-2255) := checked (by decide +kernel)
private theorem s431x1_3 : Sum (candidate 431) 193 384 10745 := join (a:=193) (n:=192) (m:=192) (z:=13000) (w:=(-2255)) s431x1_2 s431x2_3
private theorem s431x0_3 : Sum (candidate 431) 1 576 5590 := join (a:=1) (n:=192) (m:=384) (z:=(-5155)) (w:=10745) s431x0_1 s431x1_3
private theorem s431x3_4 : Sum (candidate 431) 577 192 (-16949) := checked (by decide +kernel)
private theorem s431x4_5 : Sum (candidate 431) 769 192 27591 := checked (by decide +kernel)
private theorem s431x5_6 : Sum (candidate 431) 961 192 (-37108) := checked (by decide +kernel)
private theorem s431x4_6 : Sum (candidate 431) 769 384 (-9517) := join (a:=769) (n:=192) (m:=192) (z:=27591) (w:=(-37108)) s431x4_5 s431x5_6
private theorem s431x3_6 : Sum (candidate 431) 577 576 (-26466) := join (a:=577) (n:=192) (m:=384) (z:=(-16949)) (w:=(-9517)) s431x3_4 s431x4_6
private theorem s431x0_6 : Sum (candidate 431) 1 1152 (-20876) := join (a:=1) (n:=576) (m:=576) (z:=5590) (w:=(-26466)) s431x0_3 s431x3_6
private theorem s431x6_7 : Sum (candidate 431) 1153 192 24849 := checked (by decide +kernel)
private theorem s431x7_8 : Sum (candidate 431) 1345 192 8792 := checked (by decide +kernel)
private theorem s431x8_9 : Sum (candidate 431) 1537 192 (-17686) := checked (by decide +kernel)
private theorem s431x7_9 : Sum (candidate 431) 1345 384 (-8894) := join (a:=1345) (n:=192) (m:=192) (z:=8792) (w:=(-17686)) s431x7_8 s431x8_9
private theorem s431x6_9 : Sum (candidate 431) 1153 576 15955 := join (a:=1153) (n:=192) (m:=384) (z:=24849) (w:=(-8894)) s431x6_7 s431x7_9
private theorem s431x9_10 : Sum (candidate 431) 1729 192 (-16541) := checked (by decide +kernel)
private theorem s431x10_11 : Sum (candidate 431) 1921 192 (-464) := checked (by decide +kernel)
private theorem s431x9_11 : Sum (candidate 431) 1729 384 (-17005) := join (a:=1729) (n:=192) (m:=192) (z:=(-16541)) (w:=(-464)) s431x9_10 s431x10_11
private theorem s431x11_12 : Sum (candidate 431) 2113 192 45335 := checked (by decide +kernel)
private theorem s431x12_13 : Sum (candidate 431) 2305 17 3353 := checked (by decide +kernel)
private theorem s431x11_13 : Sum (candidate 431) 2113 209 48688 := join (a:=2113) (n:=192) (m:=17) (z:=45335) (w:=3353) s431x11_12 s431x12_13
private theorem s431x9_13 : Sum (candidate 431) 1729 593 31683 := join (a:=1729) (n:=384) (m:=209) (z:=(-17005)) (w:=48688) s431x9_11 s431x11_13
private theorem s431x6_13 : Sum (candidate 431) 1153 1169 47638 := join (a:=1153) (n:=576) (m:=593) (z:=15955) (w:=31683) s431x6_9 s431x9_13
private theorem s431x0_13 : Sum (candidate 431) 1 2321 26762 := join (a:=1) (n:=1152) (m:=1169) (z:=(-20876)) (w:=47638) s431x0_6 s431x6_13
private theorem p431x0_1 : Sum (page 431) 0 32 2137351 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p431x1_2 : Sum (page 431) 32 32 (-1722321) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p431x2_3 : Sum (page 431) 64 32 (-2200930) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p431x1_3 : Sum (page 431) 32 64 (-3923251) := join (a:=32) (n:=32) (m:=32) (z:=(-1722321)) (w:=(-2200930)) p431x1_2 p431x2_3
private theorem p431x0_3 : Sum (page 431) 0 96 (-1785900) := join (a:=0) (n:=32) (m:=64) (z:=2137351) (w:=(-3923251)) p431x0_1 p431x1_3
private theorem p431x3_4 : Sum (page 431) 96 32 1560987 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p431x4_5 : Sum (page 431) 128 32 231993 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p431x3_5 : Sum (page 431) 96 64 1792980 := join (a:=96) (n:=32) (m:=32) (z:=1560987) (w:=231993) p431x3_4 p431x4_5
private theorem p431x5_6 : Sum (page 431) 160 32 75224 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p431x6_7 : Sum (page 431) 192 32 (-1016814) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p431x5_7 : Sum (page 431) 160 64 (-941590) := join (a:=160) (n:=32) (m:=32) (z:=75224) (w:=(-1016814)) p431x5_6 p431x6_7
private theorem p431x3_7 : Sum (page 431) 96 128 851390 := join (a:=96) (n:=64) (m:=64) (z:=1792980) (w:=(-941590)) p431x3_5 p431x5_7
private theorem p431x0_7 : Sum (page 431) 0 224 (-934510) := join (a:=0) (n:=96) (m:=128) (z:=(-1785900)) (w:=851390) p431x0_3 p431x3_7
private theorem p431x7_8 : Sum (page 431) 224 32 1122358 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p431x8_9 : Sum (page 431) 256 32 910858 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p431x7_9 : Sum (page 431) 224 64 2033216 := join (a:=224) (n:=32) (m:=32) (z:=1122358) (w:=910858) p431x7_8 p431x8_9
private theorem p431x9_10 : Sum (page 431) 288 32 (-1617025) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p431x10_11 : Sum (page 431) 320 32 (-521593) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p431x9_11 : Sum (page 431) 288 64 (-2138618) := join (a:=288) (n:=32) (m:=32) (z:=(-1617025)) (w:=(-521593)) p431x9_10 p431x10_11
private theorem p431x7_11 : Sum (page 431) 224 128 (-105402) := join (a:=224) (n:=64) (m:=64) (z:=2033216) (w:=(-2138618)) p431x7_9 p431x9_11
private theorem p431x11_12 : Sum (page 431) 352 32 971808 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p431x12_13 : Sum (page 431) 384 32 742951 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p431x11_13 : Sum (page 431) 352 64 1714759 := join (a:=352) (n:=32) (m:=32) (z:=971808) (w:=742951) p431x11_12 p431x12_13
private theorem p431x13_14 : Sum (page 431) 416 32 (-23074) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p431x14_15 : Sum (page 431) 448 32 (-516777) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p431x13_15 : Sum (page 431) 416 64 (-539851) := join (a:=416) (n:=32) (m:=32) (z:=(-23074)) (w:=(-516777)) p431x13_14 p431x14_15
private theorem p431x11_15 : Sum (page 431) 352 128 1174908 := join (a:=352) (n:=64) (m:=64) (z:=1714759) (w:=(-539851)) p431x11_13 p431x13_15
private theorem p431x7_15 : Sum (page 431) 224 256 1069506 := join (a:=224) (n:=128) (m:=128) (z:=(-105402)) (w:=1174908) p431x7_11 p431x11_15
private theorem p431x0_15 : Sum (page 431) 0 480 134996 := join (a:=0) (n:=224) (m:=256) (z:=(-934510)) (w:=1069506) p431x0_7 p431x7_15
private theorem p431x15_16 : Sum (page 431) 480 32 (-658222) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p431x16_17 : Sum (page 431) 512 32 562603 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p431x15_17 : Sum (page 431) 480 64 (-95619) := join (a:=480) (n:=32) (m:=32) (z:=(-658222)) (w:=562603) p431x15_16 p431x16_17
private theorem p431x17_18 : Sum (page 431) 544 32 (-674642) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p431x18_19 : Sum (page 431) 576 32 (-13305) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p431x17_19 : Sum (page 431) 544 64 (-687947) := join (a:=544) (n:=32) (m:=32) (z:=(-674642)) (w:=(-13305)) p431x17_18 p431x18_19
private theorem p431x15_19 : Sum (page 431) 480 128 (-783566) := join (a:=480) (n:=64) (m:=64) (z:=(-95619)) (w:=(-687947)) p431x15_17 p431x17_19
private theorem p431x19_20 : Sum (page 431) 608 32 1127305 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p431x20_21 : Sum (page 431) 640 32 98520 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p431x19_21 : Sum (page 431) 608 64 1225825 := join (a:=608) (n:=32) (m:=32) (z:=1127305) (w:=98520) p431x19_20 p431x20_21
private theorem p431x21_22 : Sum (page 431) 672 32 (-140627) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p431x22_23 : Sum (page 431) 704 32 (-75801) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p431x21_23 : Sum (page 431) 672 64 (-216428) := join (a:=672) (n:=32) (m:=32) (z:=(-140627)) (w:=(-75801)) p431x21_22 p431x22_23
private theorem p431x19_23 : Sum (page 431) 608 128 1009397 := join (a:=608) (n:=64) (m:=64) (z:=1225825) (w:=(-216428)) p431x19_21 p431x21_23
private theorem p431x15_23 : Sum (page 431) 480 256 225831 := join (a:=480) (n:=128) (m:=128) (z:=(-783566)) (w:=1009397) p431x15_19 p431x19_23
private theorem p431x23_24 : Sum (page 431) 736 32 (-231519) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p431x24_25 : Sum (page 431) 768 32 (-328601) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p431x23_25 : Sum (page 431) 736 64 (-560120) := join (a:=736) (n:=32) (m:=32) (z:=(-231519)) (w:=(-328601)) p431x23_24 p431x24_25
private theorem p431x25_26 : Sum (page 431) 800 32 (-235869) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p431x26_27 : Sum (page 431) 832 32 129683 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p431x25_27 : Sum (page 431) 800 64 (-106186) := join (a:=800) (n:=32) (m:=32) (z:=(-235869)) (w:=129683) p431x25_26 p431x26_27
private theorem p431x23_27 : Sum (page 431) 736 128 (-666306) := join (a:=736) (n:=64) (m:=64) (z:=(-560120)) (w:=(-106186)) p431x23_25 p431x25_27
private theorem p431x27_28 : Sum (page 431) 864 32 (-196989) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p431x28_29 : Sum (page 431) 896 32 146935 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p431x27_29 : Sum (page 431) 864 64 (-50054) := join (a:=864) (n:=32) (m:=32) (z:=(-196989)) (w:=146935) p431x27_28 p431x28_29
private theorem p431x29_30 : Sum (page 431) 928 32 678804 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p431x30_31 : Sum (page 431) 960 16 179156 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p431x29_31 : Sum (page 431) 928 48 857960 := join (a:=928) (n:=32) (m:=16) (z:=678804) (w:=179156) p431x29_30 p431x30_31
private theorem p431x27_31 : Sum (page 431) 864 112 807906 := join (a:=864) (n:=64) (m:=48) (z:=(-50054)) (w:=857960) p431x27_29 p431x29_31
private theorem p431x23_31 : Sum (page 431) 736 240 141600 := join (a:=736) (n:=128) (m:=112) (z:=(-666306)) (w:=807906) p431x23_27 p431x27_31
private theorem p431x15_31 : Sum (page 431) 480 496 367431 := join (a:=480) (n:=256) (m:=240) (z:=225831) (w:=141600) p431x15_23 p431x23_31
private theorem p431x0_31 : Sum (page 431) 0 976 502427 := join (a:=0) (n:=480) (m:=496) (z:=134996) (w:=367431) p431x0_15 p431x15_31
private theorem r431 : Mixed 431 432 := rect_one (certify (K:=2321) (blocks:=976) (s:=26762) (t:=502427) (by decide +kernel) s431x0_13 p431x0_31 (by decide +kernel))
private theorem g431 : Mixed 432 433 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s433x0_1 : Sum (candidate 433) 1 192 (-6180) := checked (by decide +kernel)
private theorem s433x1_2 : Sum (candidate 433) 193 192 13763 := checked (by decide +kernel)
private theorem s433x2_3 : Sum (candidate 433) 385 192 (-1748) := checked (by decide +kernel)
private theorem s433x1_3 : Sum (candidate 433) 193 384 12015 := join (a:=193) (n:=192) (m:=192) (z:=13763) (w:=(-1748)) s433x1_2 s433x2_3
private theorem s433x0_3 : Sum (candidate 433) 1 576 5835 := join (a:=1) (n:=192) (m:=384) (z:=(-6180)) (w:=12015) s433x0_1 s433x1_3
private theorem s433x3_4 : Sum (candidate 433) 577 192 (-16915) := checked (by decide +kernel)
private theorem s433x4_5 : Sum (candidate 433) 769 192 28393 := checked (by decide +kernel)
private theorem s433x5_6 : Sum (candidate 433) 961 192 (-39712) := checked (by decide +kernel)
private theorem s433x4_6 : Sum (candidate 433) 769 384 (-11319) := join (a:=769) (n:=192) (m:=192) (z:=28393) (w:=(-39712)) s433x4_5 s433x5_6
private theorem s433x3_6 : Sum (candidate 433) 577 576 (-28234) := join (a:=577) (n:=192) (m:=384) (z:=(-16915)) (w:=(-11319)) s433x3_4 s433x4_6
private theorem s433x0_6 : Sum (candidate 433) 1 1152 (-22399) := join (a:=1) (n:=576) (m:=576) (z:=5835) (w:=(-28234)) s433x0_3 s433x3_6
private theorem s433x6_7 : Sum (candidate 433) 1153 192 27313 := checked (by decide +kernel)
private theorem s433x7_8 : Sum (candidate 433) 1345 192 5578 := checked (by decide +kernel)
private theorem s433x8_9 : Sum (candidate 433) 1537 192 (-15824) := checked (by decide +kernel)
private theorem s433x7_9 : Sum (candidate 433) 1345 384 (-10246) := join (a:=1345) (n:=192) (m:=192) (z:=5578) (w:=(-15824)) s433x7_8 s433x8_9
private theorem s433x6_9 : Sum (candidate 433) 1153 576 17067 := join (a:=1153) (n:=192) (m:=384) (z:=27313) (w:=(-10246)) s433x6_7 s433x7_9
private theorem s433x9_10 : Sum (candidate 433) 1729 192 (-16681) := checked (by decide +kernel)
private theorem s433x10_11 : Sum (candidate 433) 1921 192 1855 := checked (by decide +kernel)
private theorem s433x9_11 : Sum (candidate 433) 1729 384 (-14826) := join (a:=1729) (n:=192) (m:=192) (z:=(-16681)) (w:=1855) s433x9_10 s433x10_11
private theorem s433x11_12 : Sum (candidate 433) 2113 192 45495 := checked (by decide +kernel)
private theorem s433x12_13 : Sum (candidate 433) 2305 6 1306 := checked (by decide +kernel)
private theorem s433x11_13 : Sum (candidate 433) 2113 198 46801 := join (a:=2113) (n:=192) (m:=6) (z:=45495) (w:=1306) s433x11_12 s433x12_13
private theorem s433x9_13 : Sum (candidate 433) 1729 582 31975 := join (a:=1729) (n:=384) (m:=198) (z:=(-14826)) (w:=46801) s433x9_11 s433x11_13
private theorem s433x6_13 : Sum (candidate 433) 1153 1158 49042 := join (a:=1153) (n:=576) (m:=582) (z:=17067) (w:=31975) s433x6_9 s433x9_13
private theorem s433x0_13 : Sum (candidate 433) 1 2310 26643 := join (a:=1) (n:=1152) (m:=1158) (z:=(-22399)) (w:=49042) s433x0_6 s433x6_13
private theorem p433x0_1 : Sum (page 433) 0 32 2127561 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p433x1_2 : Sum (page 433) 32 32 (-1714382) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p433x2_3 : Sum (page 433) 64 32 (-2190754) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p433x1_3 : Sum (page 433) 32 64 (-3905136) := join (a:=32) (n:=32) (m:=32) (z:=(-1714382)) (w:=(-2190754)) p433x1_2 p433x2_3
private theorem p433x0_3 : Sum (page 433) 0 96 (-1777575) := join (a:=0) (n:=32) (m:=64) (z:=2127561) (w:=(-3905136)) p433x0_1 p433x1_3
private theorem p433x3_4 : Sum (page 433) 96 32 1553779 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p433x4_5 : Sum (page 433) 128 32 230913 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p433x3_5 : Sum (page 433) 96 64 1784692 := join (a:=96) (n:=32) (m:=32) (z:=1553779) (w:=230913) p433x3_4 p433x4_5
private theorem p433x5_6 : Sum (page 433) 160 32 74789 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p433x6_7 : Sum (page 433) 192 32 (-1012105) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p433x5_7 : Sum (page 433) 160 64 (-937316) := join (a:=160) (n:=32) (m:=32) (z:=74789) (w:=(-1012105)) p433x5_6 p433x6_7
private theorem p433x3_7 : Sum (page 433) 96 128 847376 := join (a:=96) (n:=64) (m:=64) (z:=1784692) (w:=(-937316)) p433x3_5 p433x5_7
private theorem p433x0_7 : Sum (page 433) 0 224 (-930199) := join (a:=0) (n:=96) (m:=128) (z:=(-1777575)) (w:=847376) p433x0_3 p433x3_7
private theorem p433x7_8 : Sum (page 433) 224 32 1117081 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p433x8_9 : Sum (page 433) 256 32 906589 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p433x7_9 : Sum (page 433) 224 64 2023670 := join (a:=224) (n:=32) (m:=32) (z:=1117081) (w:=906589) p433x7_8 p433x8_9
private theorem p433x9_10 : Sum (page 433) 288 32 (-1609537) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p433x10_11 : Sum (page 433) 320 32 (-519192) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p433x9_11 : Sum (page 433) 288 64 (-2128729) := join (a:=288) (n:=32) (m:=32) (z:=(-1609537)) (w:=(-519192)) p433x9_10 p433x10_11
private theorem p433x7_11 : Sum (page 433) 224 128 (-105059) := join (a:=224) (n:=64) (m:=64) (z:=2023670) (w:=(-2128729)) p433x7_9 p433x9_11
private theorem p433x11_12 : Sum (page 433) 352 32 967317 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p433x12_13 : Sum (page 433) 384 32 739537 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p433x11_13 : Sum (page 433) 352 64 1706854 := join (a:=352) (n:=32) (m:=32) (z:=967317) (w:=739537) p433x11_12 p433x12_13
private theorem p433x13_14 : Sum (page 433) 416 32 (-23077) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p433x14_15 : Sum (page 433) 448 32 (-514298) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p433x13_15 : Sum (page 433) 416 64 (-537375) := join (a:=416) (n:=32) (m:=32) (z:=(-23077)) (w:=(-514298)) p433x13_14 p433x14_15
private theorem p433x11_15 : Sum (page 433) 352 128 1169479 := join (a:=352) (n:=64) (m:=64) (z:=1706854) (w:=(-537375)) p433x11_13 p433x13_15
private theorem p433x7_15 : Sum (page 433) 224 256 1064420 := join (a:=224) (n:=128) (m:=128) (z:=(-105059)) (w:=1169479) p433x7_11 p433x11_15
private theorem p433x0_15 : Sum (page 433) 0 480 134221 := join (a:=0) (n:=224) (m:=256) (z:=(-930199)) (w:=1064420) p433x0_7 p433x7_15
private theorem p433x15_16 : Sum (page 433) 480 32 (-655046) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p433x16_17 : Sum (page 433) 512 32 559912 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p433x15_17 : Sum (page 433) 480 64 (-95134) := join (a:=480) (n:=32) (m:=32) (z:=(-655046)) (w:=559912) p433x15_16 p433x16_17
private theorem p433x17_18 : Sum (page 433) 544 32 (-671521) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p433x18_19 : Sum (page 433) 576 32 (-13185) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p433x17_19 : Sum (page 433) 544 64 (-684706) := join (a:=544) (n:=32) (m:=32) (z:=(-671521)) (w:=(-13185)) p433x17_18 p433x18_19
private theorem p433x15_19 : Sum (page 433) 480 128 (-779840) := join (a:=480) (n:=64) (m:=64) (z:=(-95134)) (w:=(-684706)) p433x15_17 p433x17_19
private theorem p433x19_20 : Sum (page 433) 608 32 1122187 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p433x20_21 : Sum (page 433) 640 32 97992 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p433x19_21 : Sum (page 433) 608 64 1220179 := join (a:=608) (n:=32) (m:=32) (z:=1122187) (w:=97992) p433x19_20 p433x20_21
private theorem p433x21_22 : Sum (page 433) 672 32 (-139920) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p433x22_23 : Sum (page 433) 704 32 (-75593) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p433x21_23 : Sum (page 433) 672 64 (-215513) := join (a:=672) (n:=32) (m:=32) (z:=(-139920)) (w:=(-75593)) p433x21_22 p433x22_23
private theorem p433x19_23 : Sum (page 433) 608 128 1004666 := join (a:=608) (n:=64) (m:=64) (z:=1220179) (w:=(-215513)) p433x19_21 p433x21_23
private theorem p433x15_23 : Sum (page 433) 480 256 224826 := join (a:=480) (n:=128) (m:=128) (z:=(-779840)) (w:=1004666) p433x15_19 p433x19_23
private theorem p433x23_24 : Sum (page 433) 736 32 (-230386) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p433x24_25 : Sum (page 433) 768 32 (-327023) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p433x23_25 : Sum (page 433) 736 64 (-557409) := join (a:=736) (n:=32) (m:=32) (z:=(-230386)) (w:=(-327023)) p433x23_24 p433x24_25
private theorem p433x25_26 : Sum (page 433) 800 32 (-234774) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p433x26_27 : Sum (page 433) 832 32 129089 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p433x25_27 : Sum (page 433) 800 64 (-105685) := join (a:=800) (n:=32) (m:=32) (z:=(-234774)) (w:=129089) p433x25_26 p433x26_27
private theorem p433x23_27 : Sum (page 433) 736 128 (-663094) := join (a:=736) (n:=64) (m:=64) (z:=(-557409)) (w:=(-105685)) p433x23_25 p433x25_27
private theorem p433x27_28 : Sum (page 433) 864 32 (-196008) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p433x28_29 : Sum (page 433) 896 32 146184 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p433x27_29 : Sum (page 433) 864 64 (-49824) := join (a:=864) (n:=32) (m:=32) (z:=(-196008)) (w:=146184) p433x27_28 p433x28_29
private theorem p433x29_30 : Sum (page 433) 928 32 675612 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p433x30_31 : Sum (page 433) 960 16 178297 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p433x29_31 : Sum (page 433) 928 48 853909 := join (a:=928) (n:=32) (m:=16) (z:=675612) (w:=178297) p433x29_30 p433x30_31
private theorem p433x27_31 : Sum (page 433) 864 112 804085 := join (a:=864) (n:=64) (m:=48) (z:=(-49824)) (w:=853909) p433x27_29 p433x29_31
private theorem p433x23_31 : Sum (page 433) 736 240 140991 := join (a:=736) (n:=128) (m:=112) (z:=(-663094)) (w:=804085) p433x23_27 p433x27_31
private theorem p433x15_31 : Sum (page 433) 480 496 365817 := join (a:=480) (n:=256) (m:=240) (z:=224826) (w:=140991) p433x15_23 p433x23_31
private theorem p433x0_31 : Sum (page 433) 0 976 500038 := join (a:=0) (n:=480) (m:=496) (z:=134221) (w:=365817) p433x0_15 p433x15_31
private theorem r433 : Mixed 433 434 := rect_one (certify (K:=2310) (blocks:=976) (s:=26643) (t:=500038) (by decide +kernel) s433x0_13 p433x0_31 (by decide +kernel))
private theorem g433 : Mixed 434 439 := from_sparse (skip_interval (n:=5) (w:=0x2098100602) (by decide +kernel))
private theorem s439x0_1 : Sum (candidate 439) 1 192 (-8042) := checked (by decide +kernel)
private theorem s439x1_2 : Sum (candidate 439) 193 192 15518 := checked (by decide +kernel)
private theorem s439x2_3 : Sum (candidate 439) 385 192 (-1294) := checked (by decide +kernel)
private theorem s439x1_3 : Sum (candidate 439) 193 384 14224 := join (a:=193) (n:=192) (m:=192) (z:=15518) (w:=(-1294)) s439x1_2 s439x2_3
private theorem s439x0_3 : Sum (candidate 439) 1 576 6182 := join (a:=1) (n:=192) (m:=384) (z:=(-8042)) (w:=14224) s439x0_1 s439x1_3
private theorem s439x3_4 : Sum (candidate 439) 577 192 (-15744) := checked (by decide +kernel)
private theorem s439x4_5 : Sum (candidate 439) 769 192 31023 := checked (by decide +kernel)
private theorem s439x5_6 : Sum (candidate 439) 961 192 (-46915) := checked (by decide +kernel)
private theorem s439x4_6 : Sum (candidate 439) 769 384 (-15892) := join (a:=769) (n:=192) (m:=192) (z:=31023) (w:=(-46915)) s439x4_5 s439x5_6
private theorem s439x3_6 : Sum (candidate 439) 577 576 (-31636) := join (a:=577) (n:=192) (m:=384) (z:=(-15744)) (w:=(-15892)) s439x3_4 s439x4_6
private theorem s439x0_6 : Sum (candidate 439) 1 1152 (-25454) := join (a:=1) (n:=576) (m:=576) (z:=6182) (w:=(-31636)) s439x0_3 s439x3_6
private theorem s439x6_7 : Sum (candidate 439) 1153 192 32383 := checked (by decide +kernel)
private theorem s439x7_8 : Sum (candidate 439) 1345 192 (-1761) := checked (by decide +kernel)
private theorem s439x8_9 : Sum (candidate 439) 1537 192 (-12345) := checked (by decide +kernel)
private theorem s439x7_9 : Sum (candidate 439) 1345 384 (-14106) := join (a:=1345) (n:=192) (m:=192) (z:=(-1761)) (w:=(-12345)) s439x7_8 s439x8_9
private theorem s439x6_9 : Sum (candidate 439) 1153 576 18277 := join (a:=1153) (n:=192) (m:=384) (z:=32383) (w:=(-14106)) s439x6_7 s439x7_9
private theorem s439x9_10 : Sum (candidate 439) 1729 192 (-18371) := checked (by decide +kernel)
private theorem s439x10_11 : Sum (candidate 439) 1921 192 13643 := checked (by decide +kernel)
private theorem s439x11_12 : Sum (candidate 439) 2113 167 38296 := checked (by decide +kernel)
private theorem s439x10_12 : Sum (candidate 439) 1921 359 51939 := join (a:=1921) (n:=192) (m:=167) (z:=13643) (w:=38296) s439x10_11 s439x11_12
private theorem s439x9_12 : Sum (candidate 439) 1729 551 33568 := join (a:=1729) (n:=192) (m:=359) (z:=(-18371)) (w:=51939) s439x9_10 s439x10_12
private theorem s439x6_12 : Sum (candidate 439) 1153 1127 51845 := join (a:=1153) (n:=576) (m:=551) (z:=18277) (w:=33568) s439x6_9 s439x9_12
private theorem s439x0_12 : Sum (candidate 439) 1 2279 26391 := join (a:=1) (n:=1152) (m:=1127) (z:=(-25454)) (w:=51845) s439x0_6 s439x6_12
private theorem p439x0_1 : Sum (page 439) 0 32 2098482 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p439x1_2 : Sum (page 439) 32 32 (-1691050) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p439x2_3 : Sum (page 439) 64 32 (-2160780) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p439x1_3 : Sum (page 439) 32 64 (-3851830) := join (a:=32) (n:=32) (m:=32) (z:=(-1691050)) (w:=(-2160780)) p439x1_2 p439x2_3
private theorem p439x0_3 : Sum (page 439) 0 96 (-1753348) := join (a:=0) (n:=32) (m:=64) (z:=2098482) (w:=(-3851830)) p439x0_1 p439x1_3
private theorem p439x3_4 : Sum (page 439) 96 32 1532553 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p439x4_5 : Sum (page 439) 128 32 227768 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p439x3_5 : Sum (page 439) 96 64 1760321 := join (a:=96) (n:=32) (m:=32) (z:=1532553) (w:=227768) p439x3_4 p439x4_5
private theorem p439x5_6 : Sum (page 439) 160 32 73782 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p439x6_7 : Sum (page 439) 192 32 (-998240) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p439x5_7 : Sum (page 439) 160 64 (-924458) := join (a:=160) (n:=32) (m:=32) (z:=73782) (w:=(-998240)) p439x5_6 p439x6_7
private theorem p439x3_7 : Sum (page 439) 96 128 835863 := join (a:=96) (n:=64) (m:=64) (z:=1760321) (w:=(-924458)) p439x3_5 p439x5_7
private theorem p439x0_7 : Sum (page 439) 0 224 (-917485) := join (a:=0) (n:=96) (m:=128) (z:=(-1753348)) (w:=835863) p439x0_3 p439x3_7
private theorem p439x7_8 : Sum (page 439) 224 32 1101937 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p439x8_9 : Sum (page 439) 256 32 894242 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p439x7_9 : Sum (page 439) 224 64 1996179 := join (a:=224) (n:=32) (m:=32) (z:=1101937) (w:=894242) p439x7_8 p439x8_9
private theorem p439x9_10 : Sum (page 439) 288 32 (-1587566) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p439x10_11 : Sum (page 439) 320 32 (-512085) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p439x9_11 : Sum (page 439) 288 64 (-2099651) := join (a:=288) (n:=32) (m:=32) (z:=(-1587566)) (w:=(-512085)) p439x9_10 p439x10_11
private theorem p439x7_11 : Sum (page 439) 224 128 (-103472) := join (a:=224) (n:=64) (m:=64) (z:=1996179) (w:=(-2099651)) p439x7_9 p439x9_11
private theorem p439x11_12 : Sum (page 439) 352 32 954141 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p439x12_13 : Sum (page 439) 384 32 729417 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p439x11_13 : Sum (page 439) 352 64 1683558 := join (a:=352) (n:=32) (m:=32) (z:=954141) (w:=729417) p439x11_12 p439x12_13
private theorem p439x13_14 : Sum (page 439) 416 32 (-22651) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p439x14_15 : Sum (page 439) 448 32 (-507321) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p439x13_15 : Sum (page 439) 416 64 (-529972) := join (a:=416) (n:=32) (m:=32) (z:=(-22651)) (w:=(-507321)) p439x13_14 p439x14_15
private theorem p439x11_15 : Sum (page 439) 352 128 1153586 := join (a:=352) (n:=64) (m:=64) (z:=1683558) (w:=(-529972)) p439x11_13 p439x13_15
private theorem p439x7_15 : Sum (page 439) 224 256 1050114 := join (a:=224) (n:=128) (m:=128) (z:=(-103472)) (w:=1153586) p439x7_11 p439x11_15
private theorem p439x0_15 : Sum (page 439) 0 480 132629 := join (a:=0) (n:=224) (m:=256) (z:=(-917485)) (w:=1050114) p439x0_7 p439x7_15
private theorem p439x15_16 : Sum (page 439) 480 32 (-646154) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p439x16_17 : Sum (page 439) 512 32 552334 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p439x15_17 : Sum (page 439) 480 64 (-93820) := join (a:=480) (n:=32) (m:=32) (z:=(-646154)) (w:=552334) p439x15_16 p439x16_17
private theorem p439x17_18 : Sum (page 439) 544 32 (-662364) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p439x18_19 : Sum (page 439) 576 32 (-13028) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p439x17_19 : Sum (page 439) 544 64 (-675392) := join (a:=544) (n:=32) (m:=32) (z:=(-662364)) (w:=(-13028)) p439x17_18 p439x18_19
private theorem p439x15_19 : Sum (page 439) 480 128 (-769212) := join (a:=480) (n:=64) (m:=64) (z:=(-93820)) (w:=(-675392)) p439x15_17 p439x17_19
private theorem p439x19_20 : Sum (page 439) 608 32 1106772 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p439x20_21 : Sum (page 439) 640 32 96685 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p439x19_21 : Sum (page 439) 608 64 1203457 := join (a:=608) (n:=32) (m:=32) (z:=1106772) (w:=96685) p439x19_20 p439x20_21
private theorem p439x21_22 : Sum (page 439) 672 32 (-138081) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p439x22_23 : Sum (page 439) 704 32 (-74502) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p439x21_23 : Sum (page 439) 672 64 (-212583) := join (a:=672) (n:=32) (m:=32) (z:=(-138081)) (w:=(-74502)) p439x21_22 p439x22_23
private theorem p439x19_23 : Sum (page 439) 608 128 990874 := join (a:=608) (n:=64) (m:=64) (z:=1203457) (w:=(-212583)) p439x19_21 p439x21_23
private theorem p439x15_23 : Sum (page 439) 480 256 221662 := join (a:=480) (n:=128) (m:=128) (z:=(-769212)) (w:=990874) p439x15_19 p439x19_23
private theorem p439x23_24 : Sum (page 439) 736 32 (-227358) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p439x24_25 : Sum (page 439) 768 32 (-322637) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p439x23_25 : Sum (page 439) 736 64 (-549995) := join (a:=736) (n:=32) (m:=32) (z:=(-227358)) (w:=(-322637)) p439x23_24 p439x24_25
private theorem p439x25_26 : Sum (page 439) 800 32 (-231473) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p439x26_27 : Sum (page 439) 832 32 127377 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p439x25_27 : Sum (page 439) 800 64 (-104096) := join (a:=800) (n:=32) (m:=32) (z:=(-231473)) (w:=127377) p439x25_26 p439x26_27
private theorem p439x23_27 : Sum (page 439) 736 128 (-654091) := join (a:=736) (n:=64) (m:=64) (z:=(-549995)) (w:=(-104096)) p439x23_25 p439x25_27
private theorem p439x27_28 : Sum (page 439) 864 32 (-193424) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p439x28_29 : Sum (page 439) 896 32 144207 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p439x27_29 : Sum (page 439) 864 64 (-49217) := join (a:=864) (n:=32) (m:=32) (z:=(-193424)) (w:=144207) p439x27_28 p439x28_29
private theorem p439x29_30 : Sum (page 439) 928 32 666355 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p439x30_31 : Sum (page 439) 960 16 175884 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p439x29_31 : Sum (page 439) 928 48 842239 := join (a:=928) (n:=32) (m:=16) (z:=666355) (w:=175884) p439x29_30 p439x30_31
private theorem p439x27_31 : Sum (page 439) 864 112 793022 := join (a:=864) (n:=64) (m:=48) (z:=(-49217)) (w:=842239) p439x27_29 p439x29_31
private theorem p439x23_31 : Sum (page 439) 736 240 138931 := join (a:=736) (n:=128) (m:=112) (z:=(-654091)) (w:=793022) p439x23_27 p439x27_31
private theorem p439x15_31 : Sum (page 439) 480 496 360593 := join (a:=480) (n:=256) (m:=240) (z:=221662) (w:=138931) p439x15_23 p439x23_31
private theorem p439x0_31 : Sum (page 439) 0 976 493222 := join (a:=0) (n:=480) (m:=496) (z:=132629) (w:=360593) p439x0_15 p439x15_31
private theorem r439 : Mixed 439 440 := rect_one (certify (K:=2279) (blocks:=976) (s:=26391) (t:=493222) (by decide +kernel) s439x0_12 p439x0_31 (by decide +kernel))
private theorem g439 : Mixed 440 443 := from_sparse (skip_interval (n:=3) (w:=0x81208) (by decide +kernel))
private theorem s443x0_1 : Sum (candidate 443) 1 192 (-8905) := checked (by decide +kernel)
private theorem s443x1_2 : Sum (candidate 443) 193 192 18365 := checked (by decide +kernel)
private theorem s443x2_3 : Sum (candidate 443) 385 192 (-2474) := checked (by decide +kernel)
private theorem s443x1_3 : Sum (candidate 443) 193 384 15891 := join (a:=193) (n:=192) (m:=192) (z:=18365) (w:=(-2474)) s443x1_2 s443x2_3
private theorem s443x0_3 : Sum (candidate 443) 1 576 6986 := join (a:=1) (n:=192) (m:=384) (z:=(-8905)) (w:=15891) s443x0_1 s443x1_3
private theorem s443x3_4 : Sum (candidate 443) 577 192 (-16810) := checked (by decide +kernel)
private theorem s443x4_5 : Sum (candidate 443) 769 192 32491 := checked (by decide +kernel)
private theorem s443x5_6 : Sum (candidate 443) 961 192 (-50743) := checked (by decide +kernel)
private theorem s443x4_6 : Sum (candidate 443) 769 384 (-18252) := join (a:=769) (n:=192) (m:=192) (z:=32491) (w:=(-50743)) s443x4_5 s443x5_6
private theorem s443x3_6 : Sum (candidate 443) 577 576 (-35062) := join (a:=577) (n:=192) (m:=384) (z:=(-16810)) (w:=(-18252)) s443x3_4 s443x4_6
private theorem s443x0_6 : Sum (candidate 443) 1 1152 (-28076) := join (a:=1) (n:=576) (m:=576) (z:=6986) (w:=(-35062)) s443x0_3 s443x3_6
private theorem s443x6_7 : Sum (candidate 443) 1153 192 36979 := checked (by decide +kernel)
private theorem s443x7_8 : Sum (candidate 443) 1345 192 (-4620) := checked (by decide +kernel)
private theorem s443x8_9 : Sum (candidate 443) 1537 192 (-12838) := checked (by decide +kernel)
private theorem s443x7_9 : Sum (candidate 443) 1345 384 (-17458) := join (a:=1345) (n:=192) (m:=192) (z:=(-4620)) (w:=(-12838)) s443x7_8 s443x8_9
private theorem s443x6_9 : Sum (candidate 443) 1153 576 19521 := join (a:=1153) (n:=192) (m:=384) (z:=36979) (w:=(-17458)) s443x6_7 s443x7_9
private theorem s443x9_10 : Sum (candidate 443) 1729 192 (-18199) := checked (by decide +kernel)
private theorem s443x10_11 : Sum (candidate 443) 1921 192 21386 := checked (by decide +kernel)
private theorem s443x11_12 : Sum (candidate 443) 2113 146 31360 := checked (by decide +kernel)
private theorem s443x10_12 : Sum (candidate 443) 1921 338 52746 := join (a:=1921) (n:=192) (m:=146) (z:=21386) (w:=31360) s443x10_11 s443x11_12
private theorem s443x9_12 : Sum (candidate 443) 1729 530 34547 := join (a:=1729) (n:=192) (m:=338) (z:=(-18199)) (w:=52746) s443x9_10 s443x10_12
private theorem s443x6_12 : Sum (candidate 443) 1153 1106 54068 := join (a:=1153) (n:=576) (m:=530) (z:=19521) (w:=34547) s443x6_9 s443x9_12
private theorem s443x0_12 : Sum (candidate 443) 1 2258 25992 := join (a:=1) (n:=1152) (m:=1106) (z:=(-28076)) (w:=54068) s443x0_6 s443x6_12
private theorem p443x0_1 : Sum (page 443) 0 32 2079516 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p443x1_2 : Sum (page 443) 32 32 (-1675719) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p443x2_3 : Sum (page 443) 64 32 (-2141254) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p443x1_3 : Sum (page 443) 32 64 (-3816973) := join (a:=32) (n:=32) (m:=32) (z:=(-1675719)) (w:=(-2141254)) p443x1_2 p443x2_3
private theorem p443x0_3 : Sum (page 443) 0 96 (-1737457) := join (a:=0) (n:=32) (m:=64) (z:=2079516) (w:=(-3816973)) p443x0_1 p443x1_3
private theorem p443x3_4 : Sum (page 443) 96 32 1518744 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p443x4_5 : Sum (page 443) 128 32 225634 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p443x3_5 : Sum (page 443) 96 64 1744378 := join (a:=96) (n:=32) (m:=32) (z:=1518744) (w:=225634) p443x3_4 p443x4_5
private theorem p443x5_6 : Sum (page 443) 160 32 73120 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p443x6_7 : Sum (page 443) 192 32 (-989269) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p443x5_7 : Sum (page 443) 160 64 (-916149) := join (a:=160) (n:=32) (m:=32) (z:=73120) (w:=(-989269)) p443x5_6 p443x6_7
private theorem p443x3_7 : Sum (page 443) 96 128 828229 := join (a:=96) (n:=64) (m:=64) (z:=1744378) (w:=(-916149)) p443x3_5 p443x5_7
private theorem p443x0_7 : Sum (page 443) 0 224 (-909228) := join (a:=0) (n:=96) (m:=128) (z:=(-1737457)) (w:=828229) p443x0_3 p443x3_7
private theorem p443x7_8 : Sum (page 443) 224 32 1091919 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p443x8_9 : Sum (page 443) 256 32 886157 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p443x7_9 : Sum (page 443) 224 64 1978076 := join (a:=224) (n:=32) (m:=32) (z:=1091919) (w:=886157) p443x7_8 p443x8_9
private theorem p443x9_10 : Sum (page 443) 288 32 (-1573131) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p443x10_11 : Sum (page 443) 320 32 (-507494) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p443x9_11 : Sum (page 443) 288 64 (-2080625) := join (a:=288) (n:=32) (m:=32) (z:=(-1573131)) (w:=(-507494)) p443x9_10 p443x10_11
private theorem p443x7_11 : Sum (page 443) 224 128 (-102549) := join (a:=224) (n:=64) (m:=64) (z:=1978076) (w:=(-2080625)) p443x7_9 p443x9_11
private theorem p443x11_12 : Sum (page 443) 352 32 945503 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p443x12_13 : Sum (page 443) 384 32 722843 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p443x11_13 : Sum (page 443) 352 64 1668346 := join (a:=352) (n:=32) (m:=32) (z:=945503) (w:=722843) p443x11_12 p443x12_13
private theorem p443x13_14 : Sum (page 443) 416 32 (-22523) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p443x14_15 : Sum (page 443) 448 32 (-502719) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p443x13_15 : Sum (page 443) 416 64 (-525242) := join (a:=416) (n:=32) (m:=32) (z:=(-22523)) (w:=(-502719)) p443x13_14 p443x14_15
private theorem p443x11_15 : Sum (page 443) 352 128 1143104 := join (a:=352) (n:=64) (m:=64) (z:=1668346) (w:=(-525242)) p443x11_13 p443x13_15
private theorem p443x7_15 : Sum (page 443) 224 256 1040555 := join (a:=224) (n:=128) (m:=128) (z:=(-102549)) (w:=1143104) p443x7_11 p443x11_15
private theorem p443x0_15 : Sum (page 443) 0 480 131327 := join (a:=0) (n:=224) (m:=256) (z:=(-909228)) (w:=1040555) p443x0_7 p443x7_15
private theorem p443x15_16 : Sum (page 443) 480 32 (-640327) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p443x16_17 : Sum (page 443) 512 32 547271 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p443x15_17 : Sum (page 443) 480 64 (-93056) := join (a:=480) (n:=32) (m:=32) (z:=(-640327)) (w:=547271) p443x15_16 p443x16_17
private theorem p443x17_18 : Sum (page 443) 544 32 (-656360) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p443x18_19 : Sum (page 443) 576 32 (-12961) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p443x17_19 : Sum (page 443) 544 64 (-669321) := join (a:=544) (n:=32) (m:=32) (z:=(-656360)) (w:=(-12961)) p443x17_18 p443x18_19
private theorem p443x15_19 : Sum (page 443) 480 128 (-762377) := join (a:=480) (n:=64) (m:=64) (z:=(-93056)) (w:=(-669321)) p443x15_17 p443x17_19
private theorem p443x19_20 : Sum (page 443) 608 32 1096848 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p443x20_21 : Sum (page 443) 640 32 95752 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p443x19_21 : Sum (page 443) 608 64 1192600 := join (a:=608) (n:=32) (m:=32) (z:=1096848) (w:=95752) p443x19_20 p443x20_21
private theorem p443x21_22 : Sum (page 443) 672 32 (-136759) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p443x22_23 : Sum (page 443) 704 32 (-73748) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p443x21_23 : Sum (page 443) 672 64 (-210507) := join (a:=672) (n:=32) (m:=32) (z:=(-136759)) (w:=(-73748)) p443x21_22 p443x22_23
private theorem p443x19_23 : Sum (page 443) 608 128 982093 := join (a:=608) (n:=64) (m:=64) (z:=1192600) (w:=(-210507)) p443x19_21 p443x21_23
private theorem p443x15_23 : Sum (page 443) 480 256 219716 := join (a:=480) (n:=128) (m:=128) (z:=(-762377)) (w:=982093) p443x15_19 p443x19_23
private theorem p443x23_24 : Sum (page 443) 736 32 (-225206) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p443x24_25 : Sum (page 443) 768 32 (-319681) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p443x23_25 : Sum (page 443) 736 64 (-544887) := join (a:=736) (n:=32) (m:=32) (z:=(-225206)) (w:=(-319681)) p443x23_24 p443x24_25
private theorem p443x25_26 : Sum (page 443) 800 32 (-229495) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p443x26_27 : Sum (page 443) 832 32 126140 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p443x25_27 : Sum (page 443) 800 64 (-103355) := join (a:=800) (n:=32) (m:=32) (z:=(-229495)) (w:=126140) p443x25_26 p443x26_27
private theorem p443x23_27 : Sum (page 443) 736 128 (-648242) := join (a:=736) (n:=64) (m:=64) (z:=(-544887)) (w:=(-103355)) p443x23_25 p443x25_27
private theorem p443x27_28 : Sum (page 443) 864 32 (-191559) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p443x28_29 : Sum (page 443) 896 32 142866 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p443x27_29 : Sum (page 443) 864 64 (-48693) := join (a:=864) (n:=32) (m:=32) (z:=(-191559)) (w:=142866) p443x27_28 p443x28_29
private theorem p443x29_30 : Sum (page 443) 928 32 660386 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p443x30_31 : Sum (page 443) 960 16 174339 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p443x29_31 : Sum (page 443) 928 48 834725 := join (a:=928) (n:=32) (m:=16) (z:=660386) (w:=174339) p443x29_30 p443x30_31
private theorem p443x27_31 : Sum (page 443) 864 112 786032 := join (a:=864) (n:=64) (m:=48) (z:=(-48693)) (w:=834725) p443x27_29 p443x29_31
private theorem p443x23_31 : Sum (page 443) 736 240 137790 := join (a:=736) (n:=128) (m:=112) (z:=(-648242)) (w:=786032) p443x23_27 p443x27_31
private theorem p443x15_31 : Sum (page 443) 480 496 357506 := join (a:=480) (n:=256) (m:=240) (z:=219716) (w:=137790) p443x15_23 p443x23_31
private theorem p443x0_31 : Sum (page 443) 0 976 488833 := join (a:=0) (n:=480) (m:=496) (z:=131327) (w:=357506) p443x0_15 p443x15_31
private theorem r443 : Mixed 443 444 := rect_one (certify (K:=2258) (blocks:=976) (s:=25992) (t:=488833) (by decide +kernel) s443x0_12 p443x0_31 (by decide +kernel))
private theorem g443 : Mixed 444 449 := from_sparse (skip_interval (n:=5) (w:=0x7018080a04) (by decide +kernel))
private theorem s449x0_1 : Sum (candidate 449) 1 192 (-10105) := checked (by decide +kernel)
private theorem s449x1_2 : Sum (candidate 449) 193 192 22385 := checked (by decide +kernel)
private theorem s449x2_3 : Sum (candidate 449) 385 192 (-3979) := checked (by decide +kernel)
private theorem s449x1_3 : Sum (candidate 449) 193 384 18406 := join (a:=193) (n:=192) (m:=192) (z:=22385) (w:=(-3979)) s449x1_2 s449x2_3
private theorem s449x0_3 : Sum (candidate 449) 1 576 8301 := join (a:=1) (n:=192) (m:=384) (z:=(-10105)) (w:=18406) s449x0_1 s449x1_3
private theorem s449x3_4 : Sum (candidate 449) 577 192 (-17867) := checked (by decide +kernel)
private theorem s449x4_5 : Sum (candidate 449) 769 192 32518 := checked (by decide +kernel)
private theorem s449x5_6 : Sum (candidate 449) 961 192 (-54381) := checked (by decide +kernel)
private theorem s449x4_6 : Sum (candidate 449) 769 384 (-21863) := join (a:=769) (n:=192) (m:=192) (z:=32518) (w:=(-54381)) s449x4_5 s449x5_6
private theorem s449x3_6 : Sum (candidate 449) 577 576 (-39730) := join (a:=577) (n:=192) (m:=384) (z:=(-17867)) (w:=(-21863)) s449x3_4 s449x4_6
private theorem s449x0_6 : Sum (candidate 449) 1 1152 (-31429) := join (a:=1) (n:=576) (m:=576) (z:=8301) (w:=(-39730)) s449x0_3 s449x3_6
private theorem s449x6_7 : Sum (candidate 449) 1153 192 42545 := checked (by decide +kernel)
private theorem s449x7_8 : Sum (candidate 449) 1345 192 (-8471) := checked (by decide +kernel)
private theorem s449x8_9 : Sum (candidate 449) 1537 192 (-14446) := checked (by decide +kernel)
private theorem s449x7_9 : Sum (candidate 449) 1345 384 (-22917) := join (a:=1345) (n:=192) (m:=192) (z:=(-8471)) (w:=(-14446)) s449x7_8 s449x8_9
private theorem s449x6_9 : Sum (candidate 449) 1153 576 19628 := join (a:=1153) (n:=192) (m:=384) (z:=42545) (w:=(-22917)) s449x6_7 s449x7_9
private theorem s449x9_10 : Sum (candidate 449) 1729 192 (-15573) := checked (by decide +kernel)
private theorem s449x10_11 : Sum (candidate 449) 1921 192 32603 := checked (by decide +kernel)
private theorem s449x11_12 : Sum (candidate 449) 2113 116 20384 := checked (by decide +kernel)
private theorem s449x10_12 : Sum (candidate 449) 1921 308 52987 := join (a:=1921) (n:=192) (m:=116) (z:=32603) (w:=20384) s449x10_11 s449x11_12
private theorem s449x9_12 : Sum (candidate 449) 1729 500 37414 := join (a:=1729) (n:=192) (m:=308) (z:=(-15573)) (w:=52987) s449x9_10 s449x10_12
private theorem s449x6_12 : Sum (candidate 449) 1153 1076 57042 := join (a:=1153) (n:=576) (m:=500) (z:=19628) (w:=37414) s449x6_9 s449x9_12
private theorem s449x0_12 : Sum (candidate 449) 1 2228 25613 := join (a:=1) (n:=1152) (m:=1076) (z:=(-31429)) (w:=57042) s449x0_6 s449x6_12
private theorem p449x0_1 : Sum (page 449) 0 32 2051684 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p449x1_2 : Sum (page 449) 32 32 (-1653348) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p449x2_3 : Sum (page 449) 64 32 (-2112696) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p449x1_3 : Sum (page 449) 32 64 (-3766044) := join (a:=32) (n:=32) (m:=32) (z:=(-1653348)) (w:=(-2112696)) p449x1_2 p449x2_3
private theorem p449x0_3 : Sum (page 449) 0 96 (-1714360) := join (a:=0) (n:=32) (m:=64) (z:=2051684) (w:=(-3766044)) p449x0_1 p449x1_3
private theorem p449x3_4 : Sum (page 449) 96 32 1498453 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p449x4_5 : Sum (page 449) 128 32 222619 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p449x3_5 : Sum (page 449) 96 64 1721072 := join (a:=96) (n:=32) (m:=32) (z:=1498453) (w:=222619) p449x3_4 p449x4_5
private theorem p449x5_6 : Sum (page 449) 160 32 72249 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p449x6_7 : Sum (page 449) 192 32 (-976007) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p449x5_7 : Sum (page 449) 160 64 (-903758) := join (a:=160) (n:=32) (m:=32) (z:=72249) (w:=(-976007)) p449x5_6 p449x6_7
private theorem p449x3_7 : Sum (page 449) 96 128 817314 := join (a:=96) (n:=64) (m:=64) (z:=1721072) (w:=(-903758)) p449x3_5 p449x5_7
private theorem p449x0_7 : Sum (page 449) 0 224 (-897046) := join (a:=0) (n:=96) (m:=128) (z:=(-1714360)) (w:=817314) p449x0_3 p449x3_7
private theorem p449x7_8 : Sum (page 449) 224 32 1077425 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p449x8_9 : Sum (page 449) 256 32 874331 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p449x7_9 : Sum (page 449) 224 64 1951756 := join (a:=224) (n:=32) (m:=32) (z:=1077425) (w:=874331) p449x7_8 p449x8_9
private theorem p449x9_10 : Sum (page 449) 288 32 (-1552205) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p449x10_11 : Sum (page 449) 320 32 (-500715) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p449x9_11 : Sum (page 449) 288 64 (-2052920) := join (a:=288) (n:=32) (m:=32) (z:=(-1552205)) (w:=(-500715)) p449x9_10 p449x10_11
private theorem p449x7_11 : Sum (page 449) 224 128 (-101164) := join (a:=224) (n:=64) (m:=64) (z:=1951756) (w:=(-2052920)) p449x7_9 p449x9_11
private theorem p449x11_12 : Sum (page 449) 352 32 932841 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p449x12_13 : Sum (page 449) 384 32 713197 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p449x11_13 : Sum (page 449) 352 64 1646038 := join (a:=352) (n:=32) (m:=32) (z:=932841) (w:=713197) p449x11_12 p449x12_13
private theorem p449x13_14 : Sum (page 449) 416 32 (-22145) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p449x14_15 : Sum (page 449) 448 32 (-495960) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p449x13_15 : Sum (page 449) 416 64 (-518105) := join (a:=416) (n:=32) (m:=32) (z:=(-22145)) (w:=(-495960)) p449x13_14 p449x14_15
private theorem p449x11_15 : Sum (page 449) 352 128 1127933 := join (a:=352) (n:=64) (m:=64) (z:=1646038) (w:=(-518105)) p449x11_13 p449x13_15
private theorem p449x7_15 : Sum (page 449) 224 256 1026769 := join (a:=224) (n:=128) (m:=128) (z:=(-101164)) (w:=1127933) p449x7_11 p449x11_15
private theorem p449x0_15 : Sum (page 449) 0 480 129723 := join (a:=0) (n:=224) (m:=256) (z:=(-897046)) (w:=1026769) p449x0_7 p449x7_15
private theorem p449x15_16 : Sum (page 449) 480 32 (-631837) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p449x16_17 : Sum (page 449) 512 32 539950 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p449x15_17 : Sum (page 449) 480 64 (-91887) := join (a:=480) (n:=32) (m:=32) (z:=(-631837)) (w:=539950) p449x15_16 p449x16_17
private theorem p449x17_18 : Sum (page 449) 544 32 (-647638) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p449x18_19 : Sum (page 449) 576 32 (-12758) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p449x17_19 : Sum (page 449) 544 64 (-660396) := join (a:=544) (n:=32) (m:=32) (z:=(-647638)) (w:=(-12758)) p449x17_18 p449x18_19
private theorem p449x15_19 : Sum (page 449) 480 128 (-752283) := join (a:=480) (n:=64) (m:=64) (z:=(-91887)) (w:=(-660396)) p449x15_17 p449x17_19
private theorem p449x19_20 : Sum (page 449) 608 32 1082243 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p449x20_21 : Sum (page 449) 640 32 94570 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p449x19_21 : Sum (page 449) 608 64 1176813 := join (a:=608) (n:=32) (m:=32) (z:=1082243) (w:=94570) p449x19_20 p449x20_21
private theorem p449x21_22 : Sum (page 449) 672 32 (-134997) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p449x22_23 : Sum (page 449) 704 32 (-72758) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p449x21_23 : Sum (page 449) 672 64 (-207755) := join (a:=672) (n:=32) (m:=32) (z:=(-134997)) (w:=(-72758)) p449x21_22 p449x22_23
private theorem p449x19_23 : Sum (page 449) 608 128 969058 := join (a:=608) (n:=64) (m:=64) (z:=1176813) (w:=(-207755)) p449x19_21 p449x21_23
private theorem p449x15_23 : Sum (page 449) 480 256 216775 := join (a:=480) (n:=128) (m:=128) (z:=(-752283)) (w:=969058) p449x15_19 p449x19_23
private theorem p449x23_24 : Sum (page 449) 736 32 (-222287) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p449x24_25 : Sum (page 449) 768 32 (-315448) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p449x23_25 : Sum (page 449) 736 64 (-537735) := join (a:=736) (n:=32) (m:=32) (z:=(-222287)) (w:=(-315448)) p449x23_24 p449x24_25
private theorem p449x25_26 : Sum (page 449) 800 32 (-226362) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p449x26_27 : Sum (page 449) 832 32 124517 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p449x25_27 : Sum (page 449) 800 64 (-101845) := join (a:=800) (n:=32) (m:=32) (z:=(-226362)) (w:=124517) p449x25_26 p449x26_27
private theorem p449x23_27 : Sum (page 449) 736 128 (-639580) := join (a:=736) (n:=64) (m:=64) (z:=(-537735)) (w:=(-101845)) p449x23_25 p449x25_27
private theorem p449x27_28 : Sum (page 449) 864 32 (-189079) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p449x28_29 : Sum (page 449) 896 32 140965 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p449x27_29 : Sum (page 449) 864 64 (-48114) := join (a:=864) (n:=32) (m:=32) (z:=(-189079)) (w:=140965) p449x27_28 p449x28_29
private theorem p449x29_30 : Sum (page 449) 928 32 651570 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p449x30_31 : Sum (page 449) 960 16 171998 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p449x29_31 : Sum (page 449) 928 48 823568 := join (a:=928) (n:=32) (m:=16) (z:=651570) (w:=171998) p449x29_30 p449x30_31
private theorem p449x27_31 : Sum (page 449) 864 112 775454 := join (a:=864) (n:=64) (m:=48) (z:=(-48114)) (w:=823568) p449x27_29 p449x29_31
private theorem p449x23_31 : Sum (page 449) 736 240 135874 := join (a:=736) (n:=128) (m:=112) (z:=(-639580)) (w:=775454) p449x23_27 p449x27_31
private theorem p449x15_31 : Sum (page 449) 480 496 352649 := join (a:=480) (n:=256) (m:=240) (z:=216775) (w:=135874) p449x15_23 p449x23_31
private theorem p449x0_31 : Sum (page 449) 0 976 482372 := join (a:=0) (n:=480) (m:=496) (z:=129723) (w:=352649) p449x0_15 p449x15_31
private theorem r449 : Mixed 449 450 := rect_one (certify (K:=2228) (blocks:=976) (s:=25613) (t:=482372) (by decide +kernel) s449x0_12 p449x0_31 (by decide +kernel))
private theorem g449 : Mixed 450 457 := from_sparse (skip_interval (n:=7) (w:=0x200a02018101602) (by decide +kernel))
private theorem s457x0_1 : Sum (candidate 457) 1 192 (-10036) := checked (by decide +kernel)
private theorem s457x1_2 : Sum (candidate 457) 193 192 24237 := checked (by decide +kernel)
private theorem s457x2_3 : Sum (candidate 457) 385 192 (-4957) := checked (by decide +kernel)
private theorem s457x1_3 : Sum (candidate 457) 193 384 19280 := join (a:=193) (n:=192) (m:=192) (z:=24237) (w:=(-4957)) s457x1_2 s457x2_3
private theorem s457x0_3 : Sum (candidate 457) 1 576 9244 := join (a:=1) (n:=192) (m:=384) (z:=(-10036)) (w:=19280) s457x0_1 s457x1_3
private theorem s457x3_4 : Sum (candidate 457) 577 192 (-20850) := checked (by decide +kernel)
private theorem s457x4_5 : Sum (candidate 457) 769 192 30898 := checked (by decide +kernel)
private theorem s457x5_6 : Sum (candidate 457) 961 192 (-51530) := checked (by decide +kernel)
private theorem s457x4_6 : Sum (candidate 457) 769 384 (-20632) := join (a:=769) (n:=192) (m:=192) (z:=30898) (w:=(-51530)) s457x4_5 s457x5_6
private theorem s457x3_6 : Sum (candidate 457) 577 576 (-41482) := join (a:=577) (n:=192) (m:=384) (z:=(-20850)) (w:=(-20632)) s457x3_4 s457x4_6
private theorem s457x0_6 : Sum (candidate 457) 1 1152 (-32238) := join (a:=1) (n:=576) (m:=576) (z:=9244) (w:=(-41482)) s457x0_3 s457x3_6
private theorem s457x6_7 : Sum (candidate 457) 1153 192 47038 := checked (by decide +kernel)
private theorem s457x7_8 : Sum (candidate 457) 1345 192 (-12711) := checked (by decide +kernel)
private theorem s457x8_9 : Sum (candidate 457) 1537 192 (-18563) := checked (by decide +kernel)
private theorem s457x7_9 : Sum (candidate 457) 1345 384 (-31274) := join (a:=1345) (n:=192) (m:=192) (z:=(-12711)) (w:=(-18563)) s457x7_8 s457x8_9
private theorem s457x6_9 : Sum (candidate 457) 1153 576 15764 := join (a:=1153) (n:=192) (m:=384) (z:=47038) (w:=(-31274)) s457x6_7 s457x7_9
private theorem s457x9_10 : Sum (candidate 457) 1729 192 (-8667) := checked (by decide +kernel)
private theorem s457x10_11 : Sum (candidate 457) 1921 192 40074 := checked (by decide +kernel)
private theorem s457x11_12 : Sum (candidate 457) 2113 77 10418 := checked (by decide +kernel)
private theorem s457x10_12 : Sum (candidate 457) 1921 269 50492 := join (a:=1921) (n:=192) (m:=77) (z:=40074) (w:=10418) s457x10_11 s457x11_12
private theorem s457x9_12 : Sum (candidate 457) 1729 461 41825 := join (a:=1729) (n:=192) (m:=269) (z:=(-8667)) (w:=50492) s457x9_10 s457x10_12
private theorem s457x6_12 : Sum (candidate 457) 1153 1037 57589 := join (a:=1153) (n:=576) (m:=461) (z:=15764) (w:=41825) s457x6_9 s457x9_12
private theorem s457x0_12 : Sum (candidate 457) 1 2189 25351 := join (a:=1) (n:=1152) (m:=1037) (z:=(-32238)) (w:=57589) s457x0_6 s457x6_12
private theorem p457x0_1 : Sum (page 457) 0 32 2015844 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p457x1_2 : Sum (page 457) 32 32 (-1624405) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p457x2_3 : Sum (page 457) 64 32 (-2075679) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p457x1_3 : Sum (page 457) 32 64 (-3700084) := join (a:=32) (n:=32) (m:=32) (z:=(-1624405)) (w:=(-2075679)) p457x1_2 p457x2_3
private theorem p457x0_3 : Sum (page 457) 0 96 (-1684240) := join (a:=0) (n:=32) (m:=64) (z:=2015844) (w:=(-3700084)) p457x0_1 p457x1_3
private theorem p457x3_4 : Sum (page 457) 96 32 1472179 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p457x4_5 : Sum (page 457) 128 32 218708 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p457x3_5 : Sum (page 457) 96 64 1690887 := join (a:=96) (n:=32) (m:=32) (z:=1472179) (w:=218708) p457x3_4 p457x4_5
private theorem p457x5_6 : Sum (page 457) 160 32 70895 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p457x6_7 : Sum (page 457) 192 32 (-958911) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p457x5_7 : Sum (page 457) 160 64 (-888016) := join (a:=160) (n:=32) (m:=32) (z:=70895) (w:=(-958911)) p457x5_6 p457x6_7
private theorem p457x3_7 : Sum (page 457) 96 128 802871 := join (a:=96) (n:=64) (m:=64) (z:=1690887) (w:=(-888016)) p457x3_5 p457x5_7
private theorem p457x0_7 : Sum (page 457) 0 224 (-881369) := join (a:=0) (n:=96) (m:=128) (z:=(-1684240)) (w:=802871) p457x0_3 p457x3_7
private theorem p457x7_8 : Sum (page 457) 224 32 1058494 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p457x8_9 : Sum (page 457) 256 32 859063 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p457x7_9 : Sum (page 457) 224 64 1917557 := join (a:=224) (n:=32) (m:=32) (z:=1058494) (w:=859063) p457x7_8 p457x8_9
private theorem p457x9_10 : Sum (page 457) 288 32 (-1524956) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p457x10_11 : Sum (page 457) 320 32 (-491903) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p457x9_11 : Sum (page 457) 288 64 (-2016859) := join (a:=288) (n:=32) (m:=32) (z:=(-1524956)) (w:=(-491903)) p457x9_10 p457x10_11
private theorem p457x7_11 : Sum (page 457) 224 128 (-99302) := join (a:=224) (n:=64) (m:=64) (z:=1917557) (w:=(-2016859)) p457x7_9 p457x9_11
private theorem p457x11_12 : Sum (page 457) 352 32 916580 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p457x12_13 : Sum (page 457) 384 32 700685 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p457x11_13 : Sum (page 457) 352 64 1617265 := join (a:=352) (n:=32) (m:=32) (z:=916580) (w:=700685) p457x11_12 p457x12_13
private theorem p457x13_14 : Sum (page 457) 416 32 (-21769) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p457x14_15 : Sum (page 457) 448 32 (-487335) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p457x13_15 : Sum (page 457) 416 64 (-509104) := join (a:=416) (n:=32) (m:=32) (z:=(-21769)) (w:=(-487335)) p457x13_14 p457x14_15
private theorem p457x11_15 : Sum (page 457) 352 128 1108161 := join (a:=352) (n:=64) (m:=64) (z:=1617265) (w:=(-509104)) p457x11_13 p457x13_15
private theorem p457x7_15 : Sum (page 457) 224 256 1008859 := join (a:=224) (n:=128) (m:=128) (z:=(-99302)) (w:=1108161) p457x7_11 p457x11_15
private theorem p457x0_15 : Sum (page 457) 0 480 127490 := join (a:=0) (n:=224) (m:=256) (z:=(-881369)) (w:=1008859) p457x0_7 p457x7_15
private theorem p457x15_16 : Sum (page 457) 480 32 (-620762) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p457x16_17 : Sum (page 457) 512 32 530571 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p457x15_17 : Sum (page 457) 480 64 (-90191) := join (a:=480) (n:=32) (m:=32) (z:=(-620762)) (w:=530571) p457x15_16 p457x16_17
private theorem p457x17_18 : Sum (page 457) 544 32 (-636303) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p457x18_19 : Sum (page 457) 576 32 (-12586) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p457x17_19 : Sum (page 457) 544 64 (-648889) := join (a:=544) (n:=32) (m:=32) (z:=(-636303)) (w:=(-12586)) p457x17_18 p457x18_19
private theorem p457x15_19 : Sum (page 457) 480 128 (-739080) := join (a:=480) (n:=64) (m:=64) (z:=(-90191)) (w:=(-648889)) p457x15_17 p457x17_19
private theorem p457x19_20 : Sum (page 457) 608 32 1063193 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p457x20_21 : Sum (page 457) 640 32 92881 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p457x19_21 : Sum (page 457) 608 64 1156074 := join (a:=608) (n:=32) (m:=32) (z:=1063193) (w:=92881) p457x19_20 p457x20_21
private theorem p457x21_22 : Sum (page 457) 672 32 (-132668) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p457x22_23 : Sum (page 457) 704 32 (-71581) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p457x21_23 : Sum (page 457) 672 64 (-204249) := join (a:=672) (n:=32) (m:=32) (z:=(-132668)) (w:=(-71581)) p457x21_22 p457x22_23
private theorem p457x19_23 : Sum (page 457) 608 128 951825 := join (a:=608) (n:=64) (m:=64) (z:=1156074) (w:=(-204249)) p457x19_21 p457x21_23
private theorem p457x15_23 : Sum (page 457) 480 256 212745 := join (a:=480) (n:=128) (m:=128) (z:=(-739080)) (w:=951825) p457x15_19 p457x19_23
private theorem p457x23_24 : Sum (page 457) 736 32 (-218319) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p457x24_25 : Sum (page 457) 768 32 (-309791) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p457x23_25 : Sum (page 457) 736 64 (-528110) := join (a:=736) (n:=32) (m:=32) (z:=(-218319)) (w:=(-309791)) p457x23_24 p457x24_25
private theorem p457x25_26 : Sum (page 457) 800 32 (-222473) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p457x26_27 : Sum (page 457) 832 32 122244 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p457x25_27 : Sum (page 457) 800 64 (-100229) := join (a:=800) (n:=32) (m:=32) (z:=(-222473)) (w:=122244) p457x25_26 p457x26_27
private theorem p457x23_27 : Sum (page 457) 736 128 (-628339) := join (a:=736) (n:=64) (m:=64) (z:=(-528110)) (w:=(-100229)) p457x23_25 p457x25_27
private theorem p457x27_28 : Sum (page 457) 864 32 (-185794) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p457x28_29 : Sum (page 457) 896 32 138564 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p457x27_29 : Sum (page 457) 864 64 (-47230) := join (a:=864) (n:=32) (m:=32) (z:=(-185794)) (w:=138564) p457x27_28 p457x28_29
private theorem p457x29_30 : Sum (page 457) 928 32 640070 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p457x30_31 : Sum (page 457) 960 16 169006 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p457x29_31 : Sum (page 457) 928 48 809076 := join (a:=928) (n:=32) (m:=16) (z:=640070) (w:=169006) p457x29_30 p457x30_31
private theorem p457x27_31 : Sum (page 457) 864 112 761846 := join (a:=864) (n:=64) (m:=48) (z:=(-47230)) (w:=809076) p457x27_29 p457x29_31
private theorem p457x23_31 : Sum (page 457) 736 240 133507 := join (a:=736) (n:=128) (m:=112) (z:=(-628339)) (w:=761846) p457x23_27 p457x27_31
private theorem p457x15_31 : Sum (page 457) 480 496 346252 := join (a:=480) (n:=256) (m:=240) (z:=212745) (w:=133507) p457x15_23 p457x23_31
private theorem p457x0_31 : Sum (page 457) 0 976 473742 := join (a:=0) (n:=480) (m:=496) (z:=127490) (w:=346252) p457x0_15 p457x15_31
private theorem r457 : Mixed 457 458 := rect_one (certify (K:=2189) (blocks:=976) (s:=25351) (t:=473742) (by decide +kernel) s457x0_12 p457x0_31 (by decide +kernel))
private theorem g457 : Mixed 458 461 := from_sparse (skip_interval (n:=3) (w:=0x102202) (by decide +kernel))
private theorem s461x0_1 : Sum (candidate 461) 1 192 (-9918) := checked (by decide +kernel)
private theorem s461x1_2 : Sum (candidate 461) 193 192 25652 := checked (by decide +kernel)
private theorem s461x2_3 : Sum (candidate 461) 385 192 (-5378) := checked (by decide +kernel)
private theorem s461x1_3 : Sum (candidate 461) 193 384 20274 := join (a:=193) (n:=192) (m:=192) (z:=25652) (w:=(-5378)) s461x1_2 s461x2_3
private theorem s461x0_3 : Sum (candidate 461) 1 576 10356 := join (a:=1) (n:=192) (m:=384) (z:=(-9918)) (w:=20274) s461x0_1 s461x1_3
private theorem s461x3_4 : Sum (candidate 461) 577 192 (-22509) := checked (by decide +kernel)
private theorem s461x4_5 : Sum (candidate 461) 769 192 29738 := checked (by decide +kernel)
private theorem s461x5_6 : Sum (candidate 461) 961 192 (-49060) := checked (by decide +kernel)
private theorem s461x4_6 : Sum (candidate 461) 769 384 (-19322) := join (a:=769) (n:=192) (m:=192) (z:=29738) (w:=(-49060)) s461x4_5 s461x5_6
private theorem s461x3_6 : Sum (candidate 461) 577 576 (-41831) := join (a:=577) (n:=192) (m:=384) (z:=(-22509)) (w:=(-19322)) s461x3_4 s461x4_6
private theorem s461x0_6 : Sum (candidate 461) 1 1152 (-31475) := join (a:=1) (n:=576) (m:=576) (z:=10356) (w:=(-41831)) s461x0_3 s461x3_6
private theorem s461x6_7 : Sum (candidate 461) 1153 192 48394 := checked (by decide +kernel)
private theorem s461x7_8 : Sum (candidate 461) 1345 192 (-15264) := checked (by decide +kernel)
private theorem s461x8_9 : Sum (candidate 461) 1537 192 (-19777) := checked (by decide +kernel)
private theorem s461x7_9 : Sum (candidate 461) 1345 384 (-35041) := join (a:=1345) (n:=192) (m:=192) (z:=(-15264)) (w:=(-19777)) s461x7_8 s461x8_9
private theorem s461x6_9 : Sum (candidate 461) 1153 576 13353 := join (a:=1153) (n:=192) (m:=384) (z:=48394) (w:=(-35041)) s461x6_7 s461x7_9
private theorem s461x9_10 : Sum (candidate 461) 1729 192 (-7150) := checked (by decide +kernel)
private theorem s461x10_11 : Sum (candidate 461) 1921 192 41822 := checked (by decide +kernel)
private theorem s461x11_12 : Sum (candidate 461) 2113 58 8364 := checked (by decide +kernel)
private theorem s461x10_12 : Sum (candidate 461) 1921 250 50186 := join (a:=1921) (n:=192) (m:=58) (z:=41822) (w:=8364) s461x10_11 s461x11_12
private theorem s461x9_12 : Sum (candidate 461) 1729 442 43036 := join (a:=1729) (n:=192) (m:=250) (z:=(-7150)) (w:=50186) s461x9_10 s461x10_12
private theorem s461x6_12 : Sum (candidate 461) 1153 1018 56389 := join (a:=1153) (n:=576) (m:=442) (z:=13353) (w:=43036) s461x6_9 s461x9_12
private theorem s461x0_12 : Sum (candidate 461) 1 2170 24914 := join (a:=1) (n:=1152) (m:=1018) (z:=(-31475)) (w:=56389) s461x0_6 s461x6_12
private theorem p461x0_1 : Sum (page 461) 0 32 1998295 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p461x1_2 : Sum (page 461) 32 32 (-1610296) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p461x2_3 : Sum (page 461) 64 32 (-2057661) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p461x1_3 : Sum (page 461) 32 64 (-3667957) := join (a:=32) (n:=32) (m:=32) (z:=(-1610296)) (w:=(-2057661)) p461x1_2 p461x2_3
private theorem p461x0_3 : Sum (page 461) 0 96 (-1669662) := join (a:=0) (n:=32) (m:=64) (z:=1998295) (w:=(-3667957)) p461x0_1 p461x1_3
private theorem p461x3_4 : Sum (page 461) 96 32 1459460 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p461x4_5 : Sum (page 461) 128 32 216850 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p461x3_5 : Sum (page 461) 96 64 1676310 := join (a:=96) (n:=32) (m:=32) (z:=1459460) (w:=216850) p461x3_4 p461x4_5
private theorem p461x5_6 : Sum (page 461) 160 32 70327 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p461x6_7 : Sum (page 461) 192 32 (-950675) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p461x5_7 : Sum (page 461) 160 64 (-880348) := join (a:=160) (n:=32) (m:=32) (z:=70327) (w:=(-950675)) p461x5_6 p461x6_7
private theorem p461x3_7 : Sum (page 461) 96 128 795962 := join (a:=96) (n:=64) (m:=64) (z:=1676310) (w:=(-880348)) p461x3_5 p461x5_7
private theorem p461x0_7 : Sum (page 461) 0 224 (-873700) := join (a:=0) (n:=96) (m:=128) (z:=(-1669662)) (w:=795962) p461x0_3 p461x3_7
private theorem p461x7_8 : Sum (page 461) 224 32 1049324 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p461x8_9 : Sum (page 461) 256 32 851650 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p461x7_9 : Sum (page 461) 224 64 1900974 := join (a:=224) (n:=32) (m:=32) (z:=1049324) (w:=851650) p461x7_8 p461x8_9
private theorem p461x9_10 : Sum (page 461) 288 32 (-1511695) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p461x10_11 : Sum (page 461) 320 32 (-487592) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p461x9_11 : Sum (page 461) 288 64 (-1999287) := join (a:=288) (n:=32) (m:=32) (z:=(-1511695)) (w:=(-487592)) p461x9_10 p461x10_11
private theorem p461x7_11 : Sum (page 461) 224 128 (-98313) := join (a:=224) (n:=64) (m:=64) (z:=1900974) (w:=(-1999287)) p461x7_9 p461x9_11
private theorem p461x11_12 : Sum (page 461) 352 32 908532 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p461x12_13 : Sum (page 461) 384 32 694557 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p461x11_13 : Sum (page 461) 352 64 1603089 := join (a:=352) (n:=32) (m:=32) (z:=908532) (w:=694557) p461x11_12 p461x12_13
private theorem p461x13_14 : Sum (page 461) 416 32 (-21550) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p461x14_15 : Sum (page 461) 448 32 (-483110) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p461x13_15 : Sum (page 461) 416 64 (-504660) := join (a:=416) (n:=32) (m:=32) (z:=(-21550)) (w:=(-483110)) p461x13_14 p461x14_15
private theorem p461x11_15 : Sum (page 461) 352 128 1098429 := join (a:=352) (n:=64) (m:=64) (z:=1603089) (w:=(-504660)) p461x11_13 p461x13_15
private theorem p461x7_15 : Sum (page 461) 224 256 1000116 := join (a:=224) (n:=128) (m:=128) (z:=(-98313)) (w:=1098429) p461x7_11 p461x11_15
private theorem p461x0_15 : Sum (page 461) 0 480 126416 := join (a:=0) (n:=224) (m:=256) (z:=(-873700)) (w:=1000116) p461x0_7 p461x7_15
private theorem p461x15_16 : Sum (page 461) 480 32 (-615363) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p461x16_17 : Sum (page 461) 512 32 525909 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p461x15_17 : Sum (page 461) 480 64 (-89454) := join (a:=480) (n:=32) (m:=32) (z:=(-615363)) (w:=525909) p461x15_16 p461x16_17
private theorem p461x17_18 : Sum (page 461) 544 32 (-630771) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p461x18_19 : Sum (page 461) 576 32 (-12414) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p461x17_19 : Sum (page 461) 544 64 (-643185) := join (a:=544) (n:=32) (m:=32) (z:=(-630771)) (w:=(-12414)) p461x17_18 p461x18_19
private theorem p461x15_19 : Sum (page 461) 480 128 (-732639) := join (a:=480) (n:=64) (m:=64) (z:=(-89454)) (w:=(-643185)) p461x15_17 p461x17_19
private theorem p461x19_20 : Sum (page 461) 608 32 1054049 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p461x20_21 : Sum (page 461) 640 32 92045 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p461x19_21 : Sum (page 461) 608 64 1146094 := join (a:=608) (n:=32) (m:=32) (z:=1054049) (w:=92045) p461x19_20 p461x20_21
private theorem p461x21_22 : Sum (page 461) 672 32 (-131452) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p461x22_23 : Sum (page 461) 704 32 (-70867) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p461x21_23 : Sum (page 461) 672 64 (-202319) := join (a:=672) (n:=32) (m:=32) (z:=(-131452)) (w:=(-70867)) p461x21_22 p461x22_23
private theorem p461x19_23 : Sum (page 461) 608 128 943775 := join (a:=608) (n:=64) (m:=64) (z:=1146094) (w:=(-202319)) p461x19_21 p461x21_23
private theorem p461x15_23 : Sum (page 461) 480 256 211136 := join (a:=480) (n:=128) (m:=128) (z:=(-732639)) (w:=943775) p461x15_19 p461x19_23
private theorem p461x23_24 : Sum (page 461) 736 32 (-216411) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p461x24_25 : Sum (page 461) 768 32 (-307199) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p461x23_25 : Sum (page 461) 736 64 (-523610) := join (a:=736) (n:=32) (m:=32) (z:=(-216411)) (w:=(-307199)) p461x23_24 p461x24_25
private theorem p461x25_26 : Sum (page 461) 800 32 (-220541) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p461x26_27 : Sum (page 461) 832 32 121284 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p461x25_27 : Sum (page 461) 800 64 (-99257) := join (a:=800) (n:=32) (m:=32) (z:=(-220541)) (w:=121284) p461x25_26 p461x26_27
private theorem p461x23_27 : Sum (page 461) 736 128 (-622867) := join (a:=736) (n:=64) (m:=64) (z:=(-523610)) (w:=(-99257)) p461x23_25 p461x25_27
private theorem p461x27_28 : Sum (page 461) 864 32 (-184203) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p461x28_29 : Sum (page 461) 896 32 137330 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p461x27_29 : Sum (page 461) 864 64 (-46873) := join (a:=864) (n:=32) (m:=32) (z:=(-184203)) (w:=137330) p461x27_28 p461x28_29
private theorem p461x29_30 : Sum (page 461) 928 32 634530 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p461x30_31 : Sum (page 461) 960 16 167505 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p461x29_31 : Sum (page 461) 928 48 802035 := join (a:=928) (n:=32) (m:=16) (z:=634530) (w:=167505) p461x29_30 p461x30_31
private theorem p461x27_31 : Sum (page 461) 864 112 755162 := join (a:=864) (n:=64) (m:=48) (z:=(-46873)) (w:=802035) p461x27_29 p461x29_31
private theorem p461x23_31 : Sum (page 461) 736 240 132295 := join (a:=736) (n:=128) (m:=112) (z:=(-622867)) (w:=755162) p461x23_27 p461x27_31
private theorem p461x15_31 : Sum (page 461) 480 496 343431 := join (a:=480) (n:=256) (m:=240) (z:=211136) (w:=132295) p461x15_23 p461x23_31
private theorem p461x0_31 : Sum (page 461) 0 976 469847 := join (a:=0) (n:=480) (m:=496) (z:=126416) (w:=343431) p461x0_15 p461x15_31
private theorem r461 : Mixed 461 462 := rect_one (certify (K:=2170) (blocks:=976) (s:=24914) (t:=469847) (by decide +kernel) s461x0_12 p461x0_31 (by decide +kernel))
private theorem g461 : Mixed 462 463 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s463x0_1 : Sum (candidate 463) 1 192 (-9023) := checked (by decide +kernel)
private theorem s463x1_2 : Sum (candidate 463) 193 192 24818 := checked (by decide +kernel)
private theorem s463x2_3 : Sum (candidate 463) 385 192 (-6118) := checked (by decide +kernel)
private theorem s463x1_3 : Sum (candidate 463) 193 384 18700 := join (a:=193) (n:=192) (m:=192) (z:=24818) (w:=(-6118)) s463x1_2 s463x2_3
private theorem s463x0_3 : Sum (candidate 463) 1 576 9677 := join (a:=1) (n:=192) (m:=384) (z:=(-9023)) (w:=18700) s463x0_1 s463x1_3
private theorem s463x3_4 : Sum (candidate 463) 577 192 (-21854) := checked (by decide +kernel)
private theorem s463x4_5 : Sum (candidate 463) 769 192 28512 := checked (by decide +kernel)
private theorem s463x5_6 : Sum (candidate 463) 961 192 (-46855) := checked (by decide +kernel)
private theorem s463x4_6 : Sum (candidate 463) 769 384 (-18343) := join (a:=769) (n:=192) (m:=192) (z:=28512) (w:=(-46855)) s463x4_5 s463x5_6
private theorem s463x3_6 : Sum (candidate 463) 577 576 (-40197) := join (a:=577) (n:=192) (m:=384) (z:=(-21854)) (w:=(-18343)) s463x3_4 s463x4_6
private theorem s463x0_6 : Sum (candidate 463) 1 1152 (-30520) := join (a:=1) (n:=576) (m:=576) (z:=9677) (w:=(-40197)) s463x0_3 s463x3_6
private theorem s463x6_7 : Sum (candidate 463) 1153 192 48408 := checked (by decide +kernel)
private theorem s463x7_8 : Sum (candidate 463) 1345 192 (-17048) := checked (by decide +kernel)
private theorem s463x8_9 : Sum (candidate 463) 1537 192 (-18875) := checked (by decide +kernel)
private theorem s463x7_9 : Sum (candidate 463) 1345 384 (-35923) := join (a:=1345) (n:=192) (m:=192) (z:=(-17048)) (w:=(-18875)) s463x7_8 s463x8_9
private theorem s463x6_9 : Sum (candidate 463) 1153 576 12485 := join (a:=1153) (n:=192) (m:=384) (z:=48408) (w:=(-35923)) s463x6_7 s463x7_9
private theorem s463x9_10 : Sum (candidate 463) 1729 192 (-6184) := checked (by decide +kernel)
private theorem s463x10_11 : Sum (candidate 463) 1921 192 41506 := checked (by decide +kernel)
private theorem s463x11_12 : Sum (candidate 463) 2113 49 7869 := checked (by decide +kernel)
private theorem s463x10_12 : Sum (candidate 463) 1921 241 49375 := join (a:=1921) (n:=192) (m:=49) (z:=41506) (w:=7869) s463x10_11 s463x11_12
private theorem s463x9_12 : Sum (candidate 463) 1729 433 43191 := join (a:=1729) (n:=192) (m:=241) (z:=(-6184)) (w:=49375) s463x9_10 s463x10_12
private theorem s463x6_12 : Sum (candidate 463) 1153 1009 55676 := join (a:=1153) (n:=576) (m:=433) (z:=12485) (w:=43191) s463x6_9 s463x9_12
private theorem s463x0_12 : Sum (candidate 463) 1 2161 25156 := join (a:=1) (n:=1152) (m:=1009) (z:=(-30520)) (w:=55676) s463x0_6 s463x6_12
private theorem p463x0_1 : Sum (page 463) 0 32 1989656 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p463x1_2 : Sum (page 463) 32 32 (-1603323) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p463x2_3 : Sum (page 463) 64 32 (-2048767) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p463x1_3 : Sum (page 463) 32 64 (-3652090) := join (a:=32) (n:=32) (m:=32) (z:=(-1603323)) (w:=(-2048767)) p463x1_2 p463x2_3
private theorem p463x0_3 : Sum (page 463) 0 96 (-1662434) := join (a:=0) (n:=32) (m:=64) (z:=1989656) (w:=(-3652090)) p463x0_1 p463x1_3
private theorem p463x3_4 : Sum (page 463) 96 32 1453127 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p463x4_5 : Sum (page 463) 128 32 215930 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p463x3_5 : Sum (page 463) 96 64 1669057 := join (a:=96) (n:=32) (m:=32) (z:=1453127) (w:=215930) p463x3_4 p463x4_5
private theorem p463x5_6 : Sum (page 463) 160 32 69992 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p463x6_7 : Sum (page 463) 192 32 (-946493) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p463x5_7 : Sum (page 463) 160 64 (-876501) := join (a:=160) (n:=32) (m:=32) (z:=69992) (w:=(-946493)) p463x5_6 p463x6_7
private theorem p463x3_7 : Sum (page 463) 96 128 792556 := join (a:=96) (n:=64) (m:=64) (z:=1669057) (w:=(-876501)) p463x3_5 p463x5_7
private theorem p463x0_7 : Sum (page 463) 0 224 (-869878) := join (a:=0) (n:=96) (m:=128) (z:=(-1662434)) (w:=792556) p463x0_3 p463x3_7
private theorem p463x7_8 : Sum (page 463) 224 32 1044844 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p463x8_9 : Sum (page 463) 256 32 847878 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p463x7_9 : Sum (page 463) 224 64 1892722 := join (a:=224) (n:=32) (m:=32) (z:=1044844) (w:=847878) p463x7_8 p463x8_9
private theorem p463x9_10 : Sum (page 463) 288 32 (-1505245) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p463x10_11 : Sum (page 463) 320 32 (-485535) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p463x9_11 : Sum (page 463) 288 64 (-1990780) := join (a:=288) (n:=32) (m:=32) (z:=(-1505245)) (w:=(-485535)) p463x9_10 p463x10_11
private theorem p463x7_11 : Sum (page 463) 224 128 (-98058) := join (a:=224) (n:=64) (m:=64) (z:=1892722) (w:=(-1990780)) p463x7_9 p463x9_11
private theorem p463x11_12 : Sum (page 463) 352 32 904616 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p463x12_13 : Sum (page 463) 384 32 691627 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p463x11_13 : Sum (page 463) 352 64 1596243 := join (a:=352) (n:=32) (m:=32) (z:=904616) (w:=691627) p463x11_12 p463x12_13
private theorem p463x13_14 : Sum (page 463) 416 32 (-21547) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p463x14_15 : Sum (page 463) 448 32 (-480994) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p463x13_15 : Sum (page 463) 416 64 (-502541) := join (a:=416) (n:=32) (m:=32) (z:=(-21547)) (w:=(-480994)) p463x13_14 p463x14_15
private theorem p463x11_15 : Sum (page 463) 352 128 1093702 := join (a:=352) (n:=64) (m:=64) (z:=1596243) (w:=(-502541)) p463x11_13 p463x13_15
private theorem p463x7_15 : Sum (page 463) 224 256 995644 := join (a:=224) (n:=128) (m:=128) (z:=(-98058)) (w:=1093702) p463x7_11 p463x11_15
private theorem p463x0_15 : Sum (page 463) 0 480 125766 := join (a:=0) (n:=224) (m:=256) (z:=(-869878)) (w:=995644) p463x0_7 p463x7_15
private theorem p463x15_16 : Sum (page 463) 480 32 (-612647) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p463x16_17 : Sum (page 463) 512 32 523621 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p463x15_17 : Sum (page 463) 480 64 (-89026) := join (a:=480) (n:=32) (m:=32) (z:=(-612647)) (w:=523621) p463x15_16 p463x16_17
private theorem p463x17_18 : Sum (page 463) 544 32 (-628000) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p463x18_19 : Sum (page 463) 576 32 (-12461) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p463x17_19 : Sum (page 463) 544 64 (-640461) := join (a:=544) (n:=32) (m:=32) (z:=(-628000)) (w:=(-12461)) p463x17_18 p463x18_19
private theorem p463x15_19 : Sum (page 463) 480 128 (-729487) := join (a:=480) (n:=64) (m:=64) (z:=(-89026)) (w:=(-640461)) p463x15_17 p463x17_19
private theorem p463x19_20 : Sum (page 463) 608 32 1049432 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p463x20_21 : Sum (page 463) 640 32 91639 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p463x19_21 : Sum (page 463) 608 64 1141071 := join (a:=608) (n:=32) (m:=32) (z:=1049432) (w:=91639) p463x19_20 p463x20_21
private theorem p463x21_22 : Sum (page 463) 672 32 (-130896) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p463x22_23 : Sum (page 463) 704 32 (-70684) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p463x21_23 : Sum (page 463) 672 64 (-201580) := join (a:=672) (n:=32) (m:=32) (z:=(-130896)) (w:=(-70684)) p463x21_22 p463x22_23
private theorem p463x19_23 : Sum (page 463) 608 128 939491 := join (a:=608) (n:=64) (m:=64) (z:=1141071) (w:=(-201580)) p463x19_21 p463x21_23
private theorem p463x15_23 : Sum (page 463) 480 256 210004 := join (a:=480) (n:=128) (m:=128) (z:=(-729487)) (w:=939491) p463x15_19 p463x19_23
private theorem p463x23_24 : Sum (page 463) 736 32 (-215516) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p463x24_25 : Sum (page 463) 768 32 (-305861) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p463x23_25 : Sum (page 463) 736 64 (-521377) := join (a:=736) (n:=32) (m:=32) (z:=(-215516)) (w:=(-305861)) p463x23_24 p463x24_25
private theorem p463x25_26 : Sum (page 463) 800 32 (-219514) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p463x26_27 : Sum (page 463) 832 32 120665 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p463x25_27 : Sum (page 463) 800 64 (-98849) := join (a:=800) (n:=32) (m:=32) (z:=(-219514)) (w:=120665) p463x25_26 p463x26_27
private theorem p463x23_27 : Sum (page 463) 736 128 (-620226) := join (a:=736) (n:=64) (m:=64) (z:=(-521377)) (w:=(-98849)) p463x23_25 p463x25_27
private theorem p463x27_28 : Sum (page 463) 864 32 (-183350) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p463x28_29 : Sum (page 463) 896 32 136720 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p463x27_29 : Sum (page 463) 864 64 (-46630) := join (a:=864) (n:=32) (m:=32) (z:=(-183350)) (w:=136720) p463x27_28 p463x28_29
private theorem p463x29_30 : Sum (page 463) 928 32 631858 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p463x30_31 : Sum (page 463) 960 16 166781 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p463x29_31 : Sum (page 463) 928 48 798639 := join (a:=928) (n:=32) (m:=16) (z:=631858) (w:=166781) p463x29_30 p463x30_31
private theorem p463x27_31 : Sum (page 463) 864 112 752009 := join (a:=864) (n:=64) (m:=48) (z:=(-46630)) (w:=798639) p463x27_29 p463x29_31
private theorem p463x23_31 : Sum (page 463) 736 240 131783 := join (a:=736) (n:=128) (m:=112) (z:=(-620226)) (w:=752009) p463x23_27 p463x27_31
private theorem p463x15_31 : Sum (page 463) 480 496 341787 := join (a:=480) (n:=256) (m:=240) (z:=210004) (w:=131783) p463x15_23 p463x23_31
private theorem p463x0_31 : Sum (page 463) 0 976 467553 := join (a:=0) (n:=480) (m:=496) (z:=125766) (w:=341787) p463x0_15 p463x15_31
private theorem r463 : Mixed 463 464 := rect_one (certify (K:=2161) (blocks:=976) (s:=25156) (t:=467553) (by decide +kernel) s463x0_12 p463x0_31 (by decide +kernel))
private theorem g463 : Mixed 464 467 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s467x0_1 : Sum (candidate 467) 1 192 (-10627) := checked (by decide +kernel)
private theorem s467x1_2 : Sum (candidate 467) 193 192 25269 := checked (by decide +kernel)
private theorem s467x2_3 : Sum (candidate 467) 385 192 (-5385) := checked (by decide +kernel)
private theorem s467x1_3 : Sum (candidate 467) 193 384 19884 := join (a:=193) (n:=192) (m:=192) (z:=25269) (w:=(-5385)) s467x1_2 s467x2_3
private theorem s467x0_3 : Sum (candidate 467) 1 576 9257 := join (a:=1) (n:=192) (m:=384) (z:=(-10627)) (w:=19884) s467x0_1 s467x1_3
private theorem s467x3_4 : Sum (candidate 467) 577 192 (-19793) := checked (by decide +kernel)
private theorem s467x4_5 : Sum (candidate 467) 769 192 25637 := checked (by decide +kernel)
private theorem s467x5_6 : Sum (candidate 467) 961 192 (-43823) := checked (by decide +kernel)
private theorem s467x4_6 : Sum (candidate 467) 769 384 (-18186) := join (a:=769) (n:=192) (m:=192) (z:=25637) (w:=(-43823)) s467x4_5 s467x5_6
private theorem s467x3_6 : Sum (candidate 467) 577 576 (-37979) := join (a:=577) (n:=192) (m:=384) (z:=(-19793)) (w:=(-18186)) s467x3_4 s467x4_6
private theorem s467x0_6 : Sum (candidate 467) 1 1152 (-28722) := join (a:=1) (n:=576) (m:=576) (z:=9257) (w:=(-37979)) s467x0_3 s467x3_6
private theorem s467x6_7 : Sum (candidate 467) 1153 192 48237 := checked (by decide +kernel)
private theorem s467x7_8 : Sum (candidate 467) 1345 192 (-20976) := checked (by decide +kernel)
private theorem s467x8_9 : Sum (candidate 467) 1537 192 (-16001) := checked (by decide +kernel)
private theorem s467x7_9 : Sum (candidate 467) 1345 384 (-36977) := join (a:=1345) (n:=192) (m:=192) (z:=(-20976)) (w:=(-16001)) s467x7_8 s467x8_9
private theorem s467x6_9 : Sum (candidate 467) 1153 576 11260 := join (a:=1153) (n:=192) (m:=384) (z:=48237) (w:=(-36977)) s467x6_7 s467x7_9
private theorem s467x9_10 : Sum (candidate 467) 1729 192 (-6253) := checked (by decide +kernel)
private theorem s467x10_11 : Sum (candidate 467) 1921 192 43290 := checked (by decide +kernel)
private theorem s467x11_12 : Sum (candidate 467) 2113 30 5311 := checked (by decide +kernel)
private theorem s467x10_12 : Sum (candidate 467) 1921 222 48601 := join (a:=1921) (n:=192) (m:=30) (z:=43290) (w:=5311) s467x10_11 s467x11_12
private theorem s467x9_12 : Sum (candidate 467) 1729 414 42348 := join (a:=1729) (n:=192) (m:=222) (z:=(-6253)) (w:=48601) s467x9_10 s467x10_12
private theorem s467x6_12 : Sum (candidate 467) 1153 990 53608 := join (a:=1153) (n:=576) (m:=414) (z:=11260) (w:=42348) s467x6_9 s467x9_12
private theorem s467x0_12 : Sum (candidate 467) 1 2142 24886 := join (a:=1) (n:=1152) (m:=990) (z:=(-28722)) (w:=53608) s467x0_6 s467x6_12
private theorem p467x0_1 : Sum (page 467) 0 32 1972639 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p467x1_2 : Sum (page 467) 32 32 (-1589630) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p467x2_3 : Sum (page 467) 64 32 (-2031275) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p467x1_3 : Sum (page 467) 32 64 (-3620905) := join (a:=32) (n:=32) (m:=32) (z:=(-1589630)) (w:=(-2031275)) p467x1_2 p467x2_3
private theorem p467x0_3 : Sum (page 467) 0 96 (-1648266) := join (a:=0) (n:=32) (m:=64) (z:=1972639) (w:=(-3620905)) p467x0_1 p467x1_3
private theorem p467x3_4 : Sum (page 467) 96 32 1440685 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p467x4_5 : Sum (page 467) 128 32 214090 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p467x3_5 : Sum (page 467) 96 64 1654775 := join (a:=96) (n:=32) (m:=32) (z:=1440685) (w:=214090) p467x3_4 p467x4_5
private theorem p467x5_6 : Sum (page 467) 160 32 69388 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p467x6_7 : Sum (page 467) 192 32 (-938417) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p467x5_7 : Sum (page 467) 160 64 (-869029) := join (a:=160) (n:=32) (m:=32) (z:=69388) (w:=(-938417)) p467x5_6 p467x6_7
private theorem p467x3_7 : Sum (page 467) 96 128 785746 := join (a:=96) (n:=64) (m:=64) (z:=1654775) (w:=(-869029)) p467x3_5 p467x5_7
private theorem p467x0_7 : Sum (page 467) 0 224 (-862520) := join (a:=0) (n:=96) (m:=128) (z:=(-1648266)) (w:=785746) p467x0_3 p467x3_7
private theorem p467x7_8 : Sum (page 467) 224 32 1035752 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p467x8_9 : Sum (page 467) 256 32 840730 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p467x7_9 : Sum (page 467) 224 64 1876482 := join (a:=224) (n:=32) (m:=32) (z:=1035752) (w:=840730) p467x7_8 p467x8_9
private theorem p467x9_10 : Sum (page 467) 288 32 (-1492336) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p467x10_11 : Sum (page 467) 320 32 (-481331) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p467x9_11 : Sum (page 467) 288 64 (-1973667) := join (a:=288) (n:=32) (m:=32) (z:=(-1492336)) (w:=(-481331)) p467x9_10 p467x10_11
private theorem p467x7_11 : Sum (page 467) 224 128 (-97185) := join (a:=224) (n:=64) (m:=64) (z:=1876482) (w:=(-1973667)) p467x7_9 p467x9_11
private theorem p467x11_12 : Sum (page 467) 352 32 896898 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p467x12_13 : Sum (page 467) 384 32 685784 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p467x11_13 : Sum (page 467) 352 64 1582682 := join (a:=352) (n:=32) (m:=32) (z:=896898) (w:=685784) p467x11_12 p467x12_13
private theorem p467x13_14 : Sum (page 467) 416 32 (-21333) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p467x14_15 : Sum (page 467) 448 32 (-476837) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p467x13_15 : Sum (page 467) 416 64 (-498170) := join (a:=416) (n:=32) (m:=32) (z:=(-21333)) (w:=(-476837)) p467x13_14 p467x14_15
private theorem p467x11_15 : Sum (page 467) 352 128 1084512 := join (a:=352) (n:=64) (m:=64) (z:=1582682) (w:=(-498170)) p467x11_13 p467x13_15
private theorem p467x7_15 : Sum (page 467) 224 256 987327 := join (a:=224) (n:=128) (m:=128) (z:=(-97185)) (w:=1084512) p467x7_11 p467x11_15
private theorem p467x0_15 : Sum (page 467) 0 480 124807 := join (a:=0) (n:=224) (m:=256) (z:=(-862520)) (w:=987327) p467x0_7 p467x7_15
private theorem p467x15_16 : Sum (page 467) 480 32 (-607401) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p467x16_17 : Sum (page 467) 512 32 519081 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p467x15_17 : Sum (page 467) 480 64 (-88320) := join (a:=480) (n:=32) (m:=32) (z:=(-607401)) (w:=519081) p467x15_16 p467x16_17
private theorem p467x17_18 : Sum (page 467) 544 32 (-622746) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p467x18_19 : Sum (page 467) 576 32 (-12263) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p467x17_19 : Sum (page 467) 544 64 (-635009) := join (a:=544) (n:=32) (m:=32) (z:=(-622746)) (w:=(-12263)) p467x17_18 p467x18_19
private theorem p467x15_19 : Sum (page 467) 480 128 (-723329) := join (a:=480) (n:=64) (m:=64) (z:=(-88320)) (w:=(-635009)) p467x15_17 p467x17_19
private theorem p467x19_20 : Sum (page 467) 608 32 1040415 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p467x20_21 : Sum (page 467) 640 32 90831 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p467x19_21 : Sum (page 467) 608 64 1131246 := join (a:=608) (n:=32) (m:=32) (z:=1040415) (w:=90831) p467x19_20 p467x20_21
private theorem p467x21_22 : Sum (page 467) 672 32 (-129764) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p467x22_23 : Sum (page 467) 704 32 (-70031) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p467x21_23 : Sum (page 467) 672 64 (-199795) := join (a:=672) (n:=32) (m:=32) (z:=(-129764)) (w:=(-70031)) p467x21_22 p467x22_23
private theorem p467x19_23 : Sum (page 467) 608 128 931451 := join (a:=608) (n:=64) (m:=64) (z:=1131246) (w:=(-199795)) p467x19_21 p467x21_23
private theorem p467x15_23 : Sum (page 467) 480 256 208122 := join (a:=480) (n:=128) (m:=128) (z:=(-723329)) (w:=931451) p467x15_19 p467x19_23
private theorem p467x23_24 : Sum (page 467) 736 32 (-213623) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p467x24_25 : Sum (page 467) 768 32 (-303261) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p467x23_25 : Sum (page 467) 736 64 (-516884) := join (a:=736) (n:=32) (m:=32) (z:=(-213623)) (w:=(-303261)) p467x23_24 p467x24_25
private theorem p467x25_26 : Sum (page 467) 800 32 (-217813) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p467x26_27 : Sum (page 467) 832 32 119649 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p467x25_27 : Sum (page 467) 800 64 (-98164) := join (a:=800) (n:=32) (m:=32) (z:=(-217813)) (w:=119649) p467x25_26 p467x26_27
private theorem p467x23_27 : Sum (page 467) 736 128 (-615048) := join (a:=736) (n:=64) (m:=64) (z:=(-516884)) (w:=(-98164)) p467x23_25 p467x25_27
private theorem p467x27_28 : Sum (page 467) 864 32 (-181758) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p467x28_29 : Sum (page 467) 896 32 135594 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p467x27_29 : Sum (page 467) 864 64 (-46164) := join (a:=864) (n:=32) (m:=32) (z:=(-181758)) (w:=135594) p467x27_28 p467x28_29
private theorem p467x29_30 : Sum (page 467) 928 32 626455 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p467x30_31 : Sum (page 467) 960 16 165319 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p467x29_31 : Sum (page 467) 928 48 791774 := join (a:=928) (n:=32) (m:=16) (z:=626455) (w:=165319) p467x29_30 p467x30_31
private theorem p467x27_31 : Sum (page 467) 864 112 745610 := join (a:=864) (n:=64) (m:=48) (z:=(-46164)) (w:=791774) p467x27_29 p467x29_31
private theorem p467x23_31 : Sum (page 467) 736 240 130562 := join (a:=736) (n:=128) (m:=112) (z:=(-615048)) (w:=745610) p467x23_27 p467x27_31
private theorem p467x15_31 : Sum (page 467) 480 496 338684 := join (a:=480) (n:=256) (m:=240) (z:=208122) (w:=130562) p467x15_23 p467x23_31
private theorem p467x0_31 : Sum (page 467) 0 976 463491 := join (a:=0) (n:=480) (m:=496) (z:=124807) (w:=338684) p467x0_15 p467x15_31
private theorem r467 : Mixed 467 468 := rect_one (certify (K:=2142) (blocks:=976) (s:=24886) (t:=463491) (by decide +kernel) s467x0_12 p467x0_31 (by decide +kernel))
private theorem g467 : Mixed 468 479 := from_sparse (skip_interval (n:=11) (w:=0x81204098081608018080e04) (by decide +kernel))
private theorem s479x0_1 : Sum (candidate 479) 1 192 (-8127) := checked (by decide +kernel)
private theorem s479x1_2 : Sum (candidate 479) 193 192 18775 := checked (by decide +kernel)
private theorem s479x0_2 : Sum (candidate 479) 1 384 10648 := join (a:=1) (n:=192) (m:=192) (z:=(-8127)) (w:=18775) s479x0_1 s479x1_2
private theorem s479x2_3 : Sum (candidate 479) 385 192 (-478) := checked (by decide +kernel)
private theorem s479x3_4 : Sum (candidate 479) 577 192 (-18310) := checked (by decide +kernel)
private theorem s479x4_5 : Sum (candidate 479) 769 192 17746 := checked (by decide +kernel)
private theorem s479x3_5 : Sum (candidate 479) 577 384 (-564) := join (a:=577) (n:=192) (m:=192) (z:=(-18310)) (w:=17746) s479x3_4 s479x4_5
private theorem s479x2_5 : Sum (candidate 479) 385 576 (-1042) := join (a:=385) (n:=192) (m:=384) (z:=(-478)) (w:=(-564)) s479x2_3 s479x3_5
private theorem s479x0_5 : Sum (candidate 479) 1 960 9606 := join (a:=1) (n:=384) (m:=576) (z:=10648) (w:=(-1042)) s479x0_2 s479x2_5
private theorem s479x5_6 : Sum (candidate 479) 961 192 (-27539) := checked (by decide +kernel)
private theorem s479x6_7 : Sum (candidate 479) 1153 192 38139 := checked (by decide +kernel)
private theorem s479x7_8 : Sum (candidate 479) 1345 192 (-23268) := checked (by decide +kernel)
private theorem s479x6_8 : Sum (candidate 479) 1153 384 14871 := join (a:=1153) (n:=192) (m:=192) (z:=38139) (w:=(-23268)) s479x6_7 s479x7_8
private theorem s479x5_8 : Sum (candidate 479) 961 576 (-12668) := join (a:=961) (n:=192) (m:=384) (z:=(-27539)) (w:=14871) s479x5_6 s479x6_8
private theorem s479x8_9 : Sum (candidate 479) 1537 192 (-15972) := checked (by decide +kernel)
private theorem s479x9_10 : Sum (candidate 479) 1729 192 3793 := checked (by decide +kernel)
private theorem s479x10_11 : Sum (candidate 479) 1921 168 39357 := checked (by decide +kernel)
private theorem s479x9_11 : Sum (candidate 479) 1729 360 43150 := join (a:=1729) (n:=192) (m:=168) (z:=3793) (w:=39357) s479x9_10 s479x10_11
private theorem s479x8_11 : Sum (candidate 479) 1537 552 27178 := join (a:=1537) (n:=192) (m:=360) (z:=(-15972)) (w:=43150) s479x8_9 s479x9_11
private theorem s479x5_11 : Sum (candidate 479) 961 1128 14510 := join (a:=961) (n:=576) (m:=552) (z:=(-12668)) (w:=27178) s479x5_8 s479x8_11
private theorem s479x0_11 : Sum (candidate 479) 1 2088 24116 := join (a:=1) (n:=960) (m:=1128) (z:=9606) (w:=14510) s479x0_5 s479x5_11
private theorem p479x0_1 : Sum (page 479) 0 32 1923172 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p479x1_2 : Sum (page 479) 32 32 (-1549756) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p479x2_3 : Sum (page 479) 64 32 (-1980282) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p479x1_3 : Sum (page 479) 32 64 (-3530038) := join (a:=32) (n:=32) (m:=32) (z:=(-1549756)) (w:=(-1980282)) p479x1_2 p479x2_3
private theorem p479x0_3 : Sum (page 479) 0 96 (-1606866) := join (a:=0) (n:=32) (m:=64) (z:=1923172) (w:=(-3530038)) p479x0_1 p479x1_3
private theorem p479x3_4 : Sum (page 479) 96 32 1404571 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p479x4_5 : Sum (page 479) 128 32 208722 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p479x3_5 : Sum (page 479) 96 64 1613293 := join (a:=96) (n:=32) (m:=32) (z:=1404571) (w:=208722) p479x3_4 p479x4_5
private theorem p479x5_6 : Sum (page 479) 160 32 67639 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p479x6_7 : Sum (page 479) 192 32 (-914936) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p479x5_7 : Sum (page 479) 160 64 (-847297) := join (a:=160) (n:=32) (m:=32) (z:=67639) (w:=(-914936)) p479x5_6 p479x6_7
private theorem p479x3_7 : Sum (page 479) 96 128 765996 := join (a:=96) (n:=64) (m:=64) (z:=1613293) (w:=(-847297)) p479x3_5 p479x5_7
private theorem p479x0_7 : Sum (page 479) 0 224 (-840870) := join (a:=0) (n:=96) (m:=128) (z:=(-1606866)) (w:=765996) p479x0_3 p479x3_7
private theorem p479x7_8 : Sum (page 479) 224 32 1009880 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p479x8_9 : Sum (page 479) 256 32 819586 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p479x7_9 : Sum (page 479) 224 64 1829466 := join (a:=224) (n:=32) (m:=32) (z:=1009880) (w:=819586) p479x7_8 p479x8_9
private theorem p479x9_10 : Sum (page 479) 288 32 (-1454942) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p479x10_11 : Sum (page 479) 320 32 (-469351) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p479x9_11 : Sum (page 479) 288 64 (-1924293) := join (a:=288) (n:=32) (m:=32) (z:=(-1454942)) (w:=(-469351)) p479x9_10 p479x10_11
private theorem p479x7_11 : Sum (page 479) 224 128 (-94827) := join (a:=224) (n:=64) (m:=64) (z:=1829466) (w:=(-1924293)) p479x7_9 p479x9_11
private theorem p479x11_12 : Sum (page 479) 352 32 874501 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p479x12_13 : Sum (page 479) 384 32 668549 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p479x11_13 : Sum (page 479) 352 64 1543050 := join (a:=352) (n:=32) (m:=32) (z:=874501) (w:=668549) p479x11_12 p479x12_13
private theorem p479x13_14 : Sum (page 479) 416 32 (-20768) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p479x14_15 : Sum (page 479) 448 32 (-464923) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p479x13_15 : Sum (page 479) 416 64 (-485691) := join (a:=416) (n:=32) (m:=32) (z:=(-20768)) (w:=(-464923)) p479x13_14 p479x14_15
private theorem p479x11_15 : Sum (page 479) 352 128 1057359 := join (a:=352) (n:=64) (m:=64) (z:=1543050) (w:=(-485691)) p479x11_13 p479x13_15
private theorem p479x7_15 : Sum (page 479) 224 256 962532 := join (a:=224) (n:=128) (m:=128) (z:=(-94827)) (w:=1057359) p479x7_11 p479x11_15
private theorem p479x0_15 : Sum (page 479) 0 480 121662 := join (a:=0) (n:=224) (m:=256) (z:=(-840870)) (w:=962532) p479x0_7 p479x7_15
private theorem p479x15_16 : Sum (page 479) 480 32 (-592253) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p479x16_17 : Sum (page 479) 512 32 506132 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p479x15_17 : Sum (page 479) 480 64 (-86121) := join (a:=480) (n:=32) (m:=32) (z:=(-592253)) (w:=506132) p479x15_16 p479x16_17
private theorem p479x17_18 : Sum (page 479) 544 32 (-607100) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p479x18_19 : Sum (page 479) 576 32 (-11938) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p479x17_19 : Sum (page 479) 544 64 (-619038) := join (a:=544) (n:=32) (m:=32) (z:=(-607100)) (w:=(-11938)) p479x17_18 p479x18_19
private theorem p479x15_19 : Sum (page 479) 480 128 (-705159) := join (a:=480) (n:=64) (m:=64) (z:=(-86121)) (w:=(-619038)) p479x15_17 p479x17_19
private theorem p479x19_20 : Sum (page 479) 608 32 1014397 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p479x20_21 : Sum (page 479) 640 32 88616 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p479x19_21 : Sum (page 479) 608 64 1103013 := join (a:=608) (n:=32) (m:=32) (z:=1014397) (w:=88616) p479x19_20 p479x20_21
private theorem p479x21_22 : Sum (page 479) 672 32 (-126474) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p479x22_23 : Sum (page 479) 704 32 (-68252) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p479x21_23 : Sum (page 479) 672 64 (-194726) := join (a:=672) (n:=32) (m:=32) (z:=(-126474)) (w:=(-68252)) p479x21_22 p479x22_23
private theorem p479x19_23 : Sum (page 479) 608 128 908287 := join (a:=608) (n:=64) (m:=64) (z:=1103013) (w:=(-194726)) p479x19_21 p479x21_23
private theorem p479x15_23 : Sum (page 479) 480 256 203128 := join (a:=480) (n:=128) (m:=128) (z:=(-705159)) (w:=908287) p479x15_19 p479x19_23
private theorem p479x23_24 : Sum (page 479) 736 32 (-208355) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p479x24_25 : Sum (page 479) 768 32 (-295689) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p479x23_25 : Sum (page 479) 736 64 (-504044) := join (a:=736) (n:=32) (m:=32) (z:=(-208355)) (w:=(-295689)) p479x23_24 p479x24_25
private theorem p479x25_26 : Sum (page 479) 800 32 (-212218) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p479x26_27 : Sum (page 479) 832 32 116610 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p479x25_27 : Sum (page 479) 800 64 (-95608) := join (a:=800) (n:=32) (m:=32) (z:=(-212218)) (w:=116610) p479x25_26 p479x26_27
private theorem p479x23_27 : Sum (page 479) 736 128 (-599652) := join (a:=736) (n:=64) (m:=64) (z:=(-504044)) (w:=(-95608)) p479x23_25 p479x25_27
private theorem p479x27_28 : Sum (page 479) 864 32 (-177227) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p479x28_29 : Sum (page 479) 896 32 132151 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p479x27_29 : Sum (page 479) 864 64 (-45076) := join (a:=864) (n:=32) (m:=32) (z:=(-177227)) (w:=132151) p479x27_28 p479x28_29
private theorem p479x29_30 : Sum (page 479) 928 32 610666 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p479x30_31 : Sum (page 479) 960 16 161221 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p479x29_31 : Sum (page 479) 928 48 771887 := join (a:=928) (n:=32) (m:=16) (z:=610666) (w:=161221) p479x29_30 p479x30_31
private theorem p479x27_31 : Sum (page 479) 864 112 726811 := join (a:=864) (n:=64) (m:=48) (z:=(-45076)) (w:=771887) p479x27_29 p479x29_31
private theorem p479x23_31 : Sum (page 479) 736 240 127159 := join (a:=736) (n:=128) (m:=112) (z:=(-599652)) (w:=726811) p479x23_27 p479x27_31
private theorem p479x15_31 : Sum (page 479) 480 496 330287 := join (a:=480) (n:=256) (m:=240) (z:=203128) (w:=127159) p479x15_23 p479x23_31
private theorem p479x0_31 : Sum (page 479) 0 976 451949 := join (a:=0) (n:=480) (m:=496) (z:=121662) (w:=330287) p479x0_15 p479x15_31
private theorem r479 : Mixed 479 480 := rect_one (certify (K:=2088) (blocks:=976) (s:=24116) (t:=451949) (by decide +kernel) s479x0_11 p479x0_31 (by decide +kernel))
private theorem g479 : Mixed 480 487 := from_sparse (skip_interval (n:=7) (w:=0x80a04018081a0f) (by decide +kernel))
private theorem s487x0_1 : Sum (candidate 487) 1 192 (-6437) := checked (by decide +kernel)
private theorem s487x1_2 : Sum (candidate 487) 193 192 13081 := checked (by decide +kernel)
private theorem s487x0_2 : Sum (candidate 487) 1 384 6644 := join (a:=1) (n:=192) (m:=192) (z:=(-6437)) (w:=13081) s487x0_1 s487x1_2
private theorem s487x2_3 : Sum (candidate 487) 385 192 4836 := checked (by decide +kernel)
private theorem s487x3_4 : Sum (candidate 487) 577 192 (-18454) := checked (by decide +kernel)
private theorem s487x4_5 : Sum (candidate 487) 769 192 10000 := checked (by decide +kernel)
private theorem s487x3_5 : Sum (candidate 487) 577 384 (-8454) := join (a:=577) (n:=192) (m:=192) (z:=(-18454)) (w:=10000) s487x3_4 s487x4_5
private theorem s487x2_5 : Sum (candidate 487) 385 576 (-3618) := join (a:=385) (n:=192) (m:=384) (z:=4836) (w:=(-8454)) s487x2_3 s487x3_5
private theorem s487x0_5 : Sum (candidate 487) 1 960 3026 := join (a:=1) (n:=384) (m:=576) (z:=6644) (w:=(-3618)) s487x0_2 s487x2_5
private theorem s487x5_6 : Sum (candidate 487) 961 192 (-12371) := checked (by decide +kernel)
private theorem s487x6_7 : Sum (candidate 487) 1153 192 25399 := checked (by decide +kernel)
private theorem s487x7_8 : Sum (candidate 487) 1345 192 (-20706) := checked (by decide +kernel)
private theorem s487x6_8 : Sum (candidate 487) 1153 384 4693 := join (a:=1153) (n:=192) (m:=192) (z:=25399) (w:=(-20706)) s487x6_7 s487x7_8
private theorem s487x5_8 : Sum (candidate 487) 961 576 (-7678) := join (a:=961) (n:=192) (m:=384) (z:=(-12371)) (w:=4693) s487x5_6 s487x6_8
private theorem s487x8_9 : Sum (candidate 487) 1537 192 (-17952) := checked (by decide +kernel)
private theorem s487x9_10 : Sum (candidate 487) 1729 192 17429 := checked (by decide +kernel)
private theorem s487x10_11 : Sum (candidate 487) 1921 134 28886 := checked (by decide +kernel)
private theorem s487x9_11 : Sum (candidate 487) 1729 326 46315 := join (a:=1729) (n:=192) (m:=134) (z:=17429) (w:=28886) s487x9_10 s487x10_11
private theorem s487x8_11 : Sum (candidate 487) 1537 518 28363 := join (a:=1537) (n:=192) (m:=326) (z:=(-17952)) (w:=46315) s487x8_9 s487x9_11
private theorem s487x5_11 : Sum (candidate 487) 961 1094 20685 := join (a:=961) (n:=576) (m:=518) (z:=(-7678)) (w:=28363) s487x5_8 s487x8_11
private theorem s487x0_11 : Sum (candidate 487) 1 2054 23711 := join (a:=1) (n:=960) (m:=1094) (z:=3026) (w:=20685) s487x0_5 s487x5_11
private theorem p487x0_1 : Sum (page 487) 0 32 1891603 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p487x1_2 : Sum (page 487) 32 32 (-1524373) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p487x2_3 : Sum (page 487) 64 32 (-1947809) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p487x1_3 : Sum (page 487) 32 64 (-3472182) := join (a:=32) (n:=32) (m:=32) (z:=(-1524373)) (w:=(-1947809)) p487x1_2 p487x2_3
private theorem p487x0_3 : Sum (page 487) 0 96 (-1580579) := join (a:=0) (n:=32) (m:=64) (z:=1891603) (w:=(-3472182)) p487x0_1 p487x1_3
private theorem p487x3_4 : Sum (page 487) 96 32 1381558 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p487x4_5 : Sum (page 487) 128 32 205191 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p487x3_5 : Sum (page 487) 96 64 1586749 := join (a:=96) (n:=32) (m:=32) (z:=1381558) (w:=205191) p487x3_4 p487x4_5
private theorem p487x5_6 : Sum (page 487) 160 32 66553 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p487x6_7 : Sum (page 487) 192 32 (-899947) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p487x5_7 : Sum (page 487) 160 64 (-833394) := join (a:=160) (n:=32) (m:=32) (z:=66553) (w:=(-899947)) p487x5_6 p487x6_7
private theorem p487x3_7 : Sum (page 487) 96 128 753355 := join (a:=96) (n:=64) (m:=64) (z:=1586749) (w:=(-833394)) p487x3_5 p487x5_7
private theorem p487x0_7 : Sum (page 487) 0 224 (-827224) := join (a:=0) (n:=96) (m:=128) (z:=(-1580579)) (w:=753355) p487x0_3 p487x3_7
private theorem p487x7_8 : Sum (page 487) 224 32 993276 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p487x8_9 : Sum (page 487) 256 32 806139 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p487x7_9 : Sum (page 487) 224 64 1799415 := join (a:=224) (n:=32) (m:=32) (z:=993276) (w:=806139) p487x7_8 p487x8_9
private theorem p487x9_10 : Sum (page 487) 288 32 (-1430994) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p487x10_11 : Sum (page 487) 320 32 (-461655) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p487x9_11 : Sum (page 487) 288 64 (-1892649) := join (a:=288) (n:=32) (m:=32) (z:=(-1430994)) (w:=(-461655)) p487x9_10 p487x10_11
private theorem p487x7_11 : Sum (page 487) 224 128 (-93234) := join (a:=224) (n:=64) (m:=64) (z:=1799415) (w:=(-1892649)) p487x7_9 p487x9_11
private theorem p487x11_12 : Sum (page 487) 352 32 860139 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p487x12_13 : Sum (page 487) 384 32 657538 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p487x11_13 : Sum (page 487) 352 64 1517677 := join (a:=352) (n:=32) (m:=32) (z:=860139) (w:=657538) p487x11_12 p487x12_13
private theorem p487x13_14 : Sum (page 487) 416 32 (-20423) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p487x14_15 : Sum (page 487) 448 32 (-457280) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p487x13_15 : Sum (page 487) 416 64 (-477703) := join (a:=416) (n:=32) (m:=32) (z:=(-20423)) (w:=(-457280)) p487x13_14 p487x14_15
private theorem p487x11_15 : Sum (page 487) 352 128 1039974 := join (a:=352) (n:=64) (m:=64) (z:=1517677) (w:=(-477703)) p487x11_13 p487x13_15
private theorem p487x7_15 : Sum (page 487) 224 256 946740 := join (a:=224) (n:=128) (m:=128) (z:=(-93234)) (w:=1039974) p487x7_11 p487x11_15
private theorem p487x0_15 : Sum (page 487) 0 480 119516 := join (a:=0) (n:=224) (m:=256) (z:=(-827224)) (w:=946740) p487x0_7 p487x7_15
private theorem p487x15_16 : Sum (page 487) 480 32 (-582474) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p487x16_17 : Sum (page 487) 512 32 497865 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p487x15_17 : Sum (page 487) 480 64 (-84609) := join (a:=480) (n:=32) (m:=32) (z:=(-582474)) (w:=497865) p487x15_16 p487x16_17
private theorem p487x17_18 : Sum (page 487) 544 32 (-597037) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p487x18_19 : Sum (page 487) 576 32 (-11797) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p487x17_19 : Sum (page 487) 544 64 (-608834) := join (a:=544) (n:=32) (m:=32) (z:=(-597037)) (w:=(-11797)) p487x17_18 p487x18_19
private theorem p487x15_19 : Sum (page 487) 480 128 (-693443) := join (a:=480) (n:=64) (m:=64) (z:=(-84609)) (w:=(-608834)) p487x15_17 p487x17_19
private theorem p487x19_20 : Sum (page 487) 608 32 997707 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p487x20_21 : Sum (page 487) 640 32 87147 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p487x19_21 : Sum (page 487) 608 64 1084854 := join (a:=608) (n:=32) (m:=32) (z:=997707) (w:=87147) p487x19_20 p487x20_21
private theorem p487x21_22 : Sum (page 487) 672 32 (-124499) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p487x22_23 : Sum (page 487) 704 32 (-67109) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p487x21_23 : Sum (page 487) 672 64 (-191608) := join (a:=672) (n:=32) (m:=32) (z:=(-124499)) (w:=(-67109)) p487x21_22 p487x22_23
private theorem p487x19_23 : Sum (page 487) 608 128 893246 := join (a:=608) (n:=64) (m:=64) (z:=1084854) (w:=(-191608)) p487x19_21 p487x21_23
private theorem p487x15_23 : Sum (page 487) 480 256 199803 := join (a:=480) (n:=128) (m:=128) (z:=(-693443)) (w:=893246) p487x15_19 p487x19_23
private theorem p487x23_24 : Sum (page 487) 736 32 (-204921) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p487x24_25 : Sum (page 487) 768 32 (-290768) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p487x23_25 : Sum (page 487) 736 64 (-495689) := join (a:=736) (n:=32) (m:=32) (z:=(-204921)) (w:=(-290768)) p487x23_24 p487x24_25
private theorem p487x25_26 : Sum (page 487) 800 32 (-208737) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p487x26_27 : Sum (page 487) 832 32 114861 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p487x25_27 : Sum (page 487) 800 64 (-93876) := join (a:=800) (n:=32) (m:=32) (z:=(-208737)) (w:=114861) p487x25_26 p487x26_27
private theorem p487x23_27 : Sum (page 487) 736 128 (-589565) := join (a:=736) (n:=64) (m:=64) (z:=(-495689)) (w:=(-93876)) p487x23_25 p487x25_27
private theorem p487x27_28 : Sum (page 487) 864 32 (-174369) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p487x28_29 : Sum (page 487) 896 32 130031 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p487x27_29 : Sum (page 487) 864 64 (-44338) := join (a:=864) (n:=32) (m:=32) (z:=(-174369)) (w:=130031) p487x27_28 p487x28_29
private theorem p487x29_30 : Sum (page 487) 928 32 600681 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p487x30_31 : Sum (page 487) 960 16 158505 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p487x29_31 : Sum (page 487) 928 48 759186 := join (a:=928) (n:=32) (m:=16) (z:=600681) (w:=158505) p487x29_30 p487x30_31
private theorem p487x27_31 : Sum (page 487) 864 112 714848 := join (a:=864) (n:=64) (m:=48) (z:=(-44338)) (w:=759186) p487x27_29 p487x29_31
private theorem p487x23_31 : Sum (page 487) 736 240 125283 := join (a:=736) (n:=128) (m:=112) (z:=(-589565)) (w:=714848) p487x23_27 p487x27_31
private theorem p487x15_31 : Sum (page 487) 480 496 325086 := join (a:=480) (n:=256) (m:=240) (z:=199803) (w:=125283) p487x15_23 p487x23_31
private theorem p487x0_31 : Sum (page 487) 0 976 444602 := join (a:=0) (n:=480) (m:=496) (z:=119516) (w:=325086) p487x0_15 p487x15_31
private theorem r487 : Mixed 487 488 := rect_one (certify (K:=2054) (blocks:=976) (s:=23711) (t:=444602) (by decide +kernel) s487x0_11 p487x0_31 (by decide +kernel))
private theorem g487 : Mixed 488 491 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s491x0_1 : Sum (candidate 491) 1 192 (-6914) := checked (by decide +kernel)
private theorem s491x1_2 : Sum (candidate 491) 193 192 10487 := checked (by decide +kernel)
private theorem s491x0_2 : Sum (candidate 491) 1 384 3573 := join (a:=1) (n:=192) (m:=192) (z:=(-6914)) (w:=10487) s491x0_1 s491x1_2
private theorem s491x2_3 : Sum (candidate 491) 385 192 8022 := checked (by decide +kernel)
private theorem s491x3_4 : Sum (candidate 491) 577 192 (-19399) := checked (by decide +kernel)
private theorem s491x4_5 : Sum (candidate 491) 769 192 6958 := checked (by decide +kernel)
private theorem s491x3_5 : Sum (candidate 491) 577 384 (-12441) := join (a:=577) (n:=192) (m:=192) (z:=(-19399)) (w:=6958) s491x3_4 s491x4_5
private theorem s491x2_5 : Sum (candidate 491) 385 576 (-4419) := join (a:=385) (n:=192) (m:=384) (z:=8022) (w:=(-12441)) s491x2_3 s491x3_5
private theorem s491x0_5 : Sum (candidate 491) 1 960 (-846) := join (a:=1) (n:=384) (m:=576) (z:=3573) (w:=(-4419)) s491x0_2 s491x2_5
private theorem s491x5_6 : Sum (candidate 491) 961 192 (-4659) := checked (by decide +kernel)
private theorem s491x6_7 : Sum (candidate 491) 1153 192 17913 := checked (by decide +kernel)
private theorem s491x7_8 : Sum (candidate 491) 1345 192 (-17955) := checked (by decide +kernel)
private theorem s491x6_8 : Sum (candidate 491) 1153 384 (-42) := join (a:=1153) (n:=192) (m:=192) (z:=17913) (w:=(-17955)) s491x6_7 s491x7_8
private theorem s491x5_8 : Sum (candidate 491) 961 576 (-4701) := join (a:=961) (n:=192) (m:=384) (z:=(-4659)) (w:=(-42)) s491x5_6 s491x6_8
private theorem s491x8_9 : Sum (candidate 491) 1537 192 (-18699) := checked (by decide +kernel)
private theorem s491x9_10 : Sum (candidate 491) 1729 192 25079 := checked (by decide +kernel)
private theorem s491x10_11 : Sum (candidate 491) 1921 117 22514 := checked (by decide +kernel)
private theorem s491x9_11 : Sum (candidate 491) 1729 309 47593 := join (a:=1729) (n:=192) (m:=117) (z:=25079) (w:=22514) s491x9_10 s491x10_11
private theorem s491x8_11 : Sum (candidate 491) 1537 501 28894 := join (a:=1537) (n:=192) (m:=309) (z:=(-18699)) (w:=47593) s491x8_9 s491x9_11
private theorem s491x5_11 : Sum (candidate 491) 961 1077 24193 := join (a:=961) (n:=576) (m:=501) (z:=(-4701)) (w:=28894) s491x5_8 s491x8_11
private theorem s491x0_11 : Sum (candidate 491) 1 2037 23347 := join (a:=1) (n:=960) (m:=1077) (z:=(-846)) (w:=24193) s491x0_5 s491x5_11
private theorem p491x0_1 : Sum (page 491) 0 32 1876245 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p491x1_2 : Sum (page 491) 32 32 (-1511911) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p491x2_3 : Sum (page 491) 64 32 (-1931925) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p491x1_3 : Sum (page 491) 32 64 (-3443836) := join (a:=32) (n:=32) (m:=32) (z:=(-1511911)) (w:=(-1931925)) p491x1_2 p491x2_3
private theorem p491x0_3 : Sum (page 491) 0 96 (-1567591) := join (a:=0) (n:=32) (m:=64) (z:=1876245) (w:=(-3443836)) p491x0_1 p491x1_3
private theorem p491x3_4 : Sum (page 491) 96 32 1370247 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p491x4_5 : Sum (page 491) 128 32 203577 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p491x3_5 : Sum (page 491) 96 64 1573824 := join (a:=96) (n:=32) (m:=32) (z:=1370247) (w:=203577) p491x3_4 p491x4_5
private theorem p491x5_6 : Sum (page 491) 160 32 65978 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p491x6_7 : Sum (page 491) 192 32 (-892485) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p491x5_7 : Sum (page 491) 160 64 (-826507) := join (a:=160) (n:=32) (m:=32) (z:=65978) (w:=(-892485)) p491x5_6 p491x6_7
private theorem p491x3_7 : Sum (page 491) 96 128 747317 := join (a:=96) (n:=64) (m:=64) (z:=1573824) (w:=(-826507)) p491x3_5 p491x5_7
private theorem p491x0_7 : Sum (page 491) 0 224 (-820274) := join (a:=0) (n:=96) (m:=128) (z:=(-1567591)) (w:=747317) p491x0_3 p491x3_7
private theorem p491x7_8 : Sum (page 491) 224 32 985254 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p491x8_9 : Sum (page 491) 256 32 799550 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p491x7_9 : Sum (page 491) 224 64 1784804 := join (a:=224) (n:=32) (m:=32) (z:=985254) (w:=799550) p491x7_8 p491x8_9
private theorem p491x9_10 : Sum (page 491) 288 32 (-1419330) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p491x10_11 : Sum (page 491) 320 32 (-457908) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p491x9_11 : Sum (page 491) 288 64 (-1877238) := join (a:=288) (n:=32) (m:=32) (z:=(-1419330)) (w:=(-457908)) p491x9_10 p491x10_11
private theorem p491x7_11 : Sum (page 491) 224 128 (-92434) := join (a:=224) (n:=64) (m:=64) (z:=1784804) (w:=(-1877238)) p491x7_9 p491x9_11
private theorem p491x11_12 : Sum (page 491) 352 32 853064 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p491x12_13 : Sum (page 491) 384 32 652169 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p491x11_13 : Sum (page 491) 352 64 1505233 := join (a:=352) (n:=32) (m:=32) (z:=853064) (w:=652169) p491x11_12 p491x12_13
private theorem p491x13_14 : Sum (page 491) 416 32 (-20262) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p491x14_15 : Sum (page 491) 448 32 (-453609) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p491x13_15 : Sum (page 491) 416 64 (-473871) := join (a:=416) (n:=32) (m:=32) (z:=(-20262)) (w:=(-453609)) p491x13_14 p491x14_15
private theorem p491x11_15 : Sum (page 491) 352 128 1031362 := join (a:=352) (n:=64) (m:=64) (z:=1505233) (w:=(-473871)) p491x11_13 p491x13_15
private theorem p491x7_15 : Sum (page 491) 224 256 938928 := join (a:=224) (n:=128) (m:=128) (z:=(-92434)) (w:=1031362) p491x7_11 p491x11_15
private theorem p491x0_15 : Sum (page 491) 0 480 118654 := join (a:=0) (n:=224) (m:=256) (z:=(-820274)) (w:=938928) p491x0_7 p491x7_15
private theorem p491x15_16 : Sum (page 491) 480 32 (-577754) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p491x16_17 : Sum (page 491) 512 32 493862 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p491x15_17 : Sum (page 491) 480 64 (-83892) := join (a:=480) (n:=32) (m:=32) (z:=(-577754)) (w:=493862) p491x15_16 p491x16_17
private theorem p491x17_18 : Sum (page 491) 544 32 (-592223) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p491x18_19 : Sum (page 491) 576 32 (-11710) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p491x17_19 : Sum (page 491) 544 64 (-603933) := join (a:=544) (n:=32) (m:=32) (z:=(-592223)) (w:=(-11710)) p491x17_18 p491x18_19
private theorem p491x15_19 : Sum (page 491) 480 128 (-687825) := join (a:=480) (n:=64) (m:=64) (z:=(-83892)) (w:=(-603933)) p491x15_17 p491x17_19
private theorem p491x19_20 : Sum (page 491) 608 32 989508 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p491x20_21 : Sum (page 491) 640 32 86359 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p491x19_21 : Sum (page 491) 608 64 1075867 := join (a:=608) (n:=32) (m:=32) (z:=989508) (w:=86359) p491x19_20 p491x20_21
private theorem p491x21_22 : Sum (page 491) 672 32 (-123338) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p491x22_23 : Sum (page 491) 704 32 (-66607) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p491x21_23 : Sum (page 491) 672 64 (-189945) := join (a:=672) (n:=32) (m:=32) (z:=(-123338)) (w:=(-66607)) p491x21_22 p491x22_23
private theorem p491x19_23 : Sum (page 491) 608 128 885922 := join (a:=608) (n:=64) (m:=64) (z:=1075867) (w:=(-189945)) p491x19_21 p491x21_23
private theorem p491x15_23 : Sum (page 491) 480 256 198097 := join (a:=480) (n:=128) (m:=128) (z:=(-687825)) (w:=885922) p491x15_19 p491x19_23
private theorem p491x23_24 : Sum (page 491) 736 32 (-203168) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p491x24_25 : Sum (page 491) 768 32 (-288372) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p491x23_25 : Sum (page 491) 736 64 (-491540) := join (a:=736) (n:=32) (m:=32) (z:=(-203168)) (w:=(-288372)) p491x23_24 p491x24_25
private theorem p491x25_26 : Sum (page 491) 800 32 (-207020) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p491x26_27 : Sum (page 491) 832 32 113845 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p491x25_27 : Sum (page 491) 800 64 (-93175) := join (a:=800) (n:=32) (m:=32) (z:=(-207020)) (w:=113845) p491x25_26 p491x26_27
private theorem p491x23_27 : Sum (page 491) 736 128 (-584715) := join (a:=736) (n:=64) (m:=64) (z:=(-491540)) (w:=(-93175)) p491x23_25 p491x25_27
private theorem p491x27_28 : Sum (page 491) 864 32 (-172890) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p491x28_29 : Sum (page 491) 896 32 128925 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p491x27_29 : Sum (page 491) 864 64 (-43965) := join (a:=864) (n:=32) (m:=32) (z:=(-172890)) (w:=128925) p491x27_28 p491x28_29
private theorem p491x29_30 : Sum (page 491) 928 32 595791 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p491x30_31 : Sum (page 491) 960 16 157228 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p491x29_31 : Sum (page 491) 928 48 753019 := join (a:=928) (n:=32) (m:=16) (z:=595791) (w:=157228) p491x29_30 p491x30_31
private theorem p491x27_31 : Sum (page 491) 864 112 709054 := join (a:=864) (n:=64) (m:=48) (z:=(-43965)) (w:=753019) p491x27_29 p491x29_31
private theorem p491x23_31 : Sum (page 491) 736 240 124339 := join (a:=736) (n:=128) (m:=112) (z:=(-584715)) (w:=709054) p491x23_27 p491x27_31
private theorem p491x15_31 : Sum (page 491) 480 496 322436 := join (a:=480) (n:=256) (m:=240) (z:=198097) (w:=124339) p491x15_23 p491x23_31
private theorem p491x0_31 : Sum (page 491) 0 976 441090 := join (a:=0) (n:=480) (m:=496) (z:=118654) (w:=322436) p491x0_15 p491x15_31
private theorem r491 : Mixed 491 492 := rect_one (certify (K:=2037) (blocks:=976) (s:=23347) (t:=441090) (by decide +kernel) s491x0_11 p491x0_31 (by decide +kernel))
private theorem g491 : Mixed 492 499 := from_sparse (skip_interval (n:=7) (w:=0x80e10048082204) (by decide +kernel))
private theorem s499x0_1 : Sum (candidate 499) 1 192 (-3286) := checked (by decide +kernel)
private theorem s499x1_2 : Sum (candidate 499) 193 192 2969 := checked (by decide +kernel)
private theorem s499x0_2 : Sum (candidate 499) 1 384 (-317) := join (a:=1) (n:=192) (m:=192) (z:=(-3286)) (w:=2969) s499x0_1 s499x1_2
private theorem s499x2_3 : Sum (candidate 499) 385 192 9851 := checked (by decide +kernel)
private theorem s499x3_4 : Sum (candidate 499) 577 192 (-14595) := checked (by decide +kernel)
private theorem s499x4_5 : Sum (candidate 499) 769 192 (-1943) := checked (by decide +kernel)
private theorem s499x3_5 : Sum (candidate 499) 577 384 (-16538) := join (a:=577) (n:=192) (m:=192) (z:=(-14595)) (w:=(-1943)) s499x3_4 s499x4_5
private theorem s499x2_5 : Sum (candidate 499) 385 576 (-6687) := join (a:=385) (n:=192) (m:=384) (z:=9851) (w:=(-16538)) s499x2_3 s499x3_5
private theorem s499x0_5 : Sum (candidate 499) 1 960 (-7004) := join (a:=1) (n:=384) (m:=576) (z:=(-317)) (w:=(-6687)) s499x0_2 s499x2_5
private theorem s499x5_6 : Sum (candidate 499) 961 192 7971 := checked (by decide +kernel)
private theorem s499x6_7 : Sum (candidate 499) 1153 192 4714 := checked (by decide +kernel)
private theorem s499x7_8 : Sum (candidate 499) 1345 192 (-13517) := checked (by decide +kernel)
private theorem s499x6_8 : Sum (candidate 499) 1153 384 (-8803) := join (a:=1153) (n:=192) (m:=192) (z:=4714) (w:=(-13517)) s499x6_7 s499x7_8
private theorem s499x5_8 : Sum (candidate 499) 961 576 (-832) := join (a:=961) (n:=192) (m:=384) (z:=7971) (w:=(-8803)) s499x5_6 s499x6_8
private theorem s499x8_9 : Sum (candidate 499) 1537 192 (-16429) := checked (by decide +kernel)
private theorem s499x9_10 : Sum (candidate 499) 1729 192 34811 := checked (by decide +kernel)
private theorem s499x10_11 : Sum (candidate 499) 1921 85 12631 := checked (by decide +kernel)
private theorem s499x9_11 : Sum (candidate 499) 1729 277 47442 := join (a:=1729) (n:=192) (m:=85) (z:=34811) (w:=12631) s499x9_10 s499x10_11
private theorem s499x8_11 : Sum (candidate 499) 1537 469 31013 := join (a:=1537) (n:=192) (m:=277) (z:=(-16429)) (w:=47442) s499x8_9 s499x9_11
private theorem s499x5_11 : Sum (candidate 499) 961 1045 30181 := join (a:=961) (n:=576) (m:=469) (z:=(-832)) (w:=31013) s499x5_8 s499x8_11
private theorem s499x0_11 : Sum (candidate 499) 1 2005 23177 := join (a:=1) (n:=960) (m:=1045) (z:=(-7004)) (w:=30181) s499x0_5 s499x5_11
private theorem p499x0_1 : Sum (page 499) 0 32 1846114 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p499x1_2 : Sum (page 499) 32 32 (-1487613) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p499x2_3 : Sum (page 499) 64 32 (-1901041) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p499x1_3 : Sum (page 499) 32 64 (-3388654) := join (a:=32) (n:=32) (m:=32) (z:=(-1487613)) (w:=(-1901041)) p499x1_2 p499x2_3
private theorem p499x0_3 : Sum (page 499) 0 96 (-1542540) := join (a:=0) (n:=32) (m:=64) (z:=1846114) (w:=(-3388654)) p499x0_1 p499x1_3
private theorem p499x3_4 : Sum (page 499) 96 32 1348295 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p499x4_5 : Sum (page 499) 128 32 200341 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p499x3_5 : Sum (page 499) 96 64 1548636 := join (a:=96) (n:=32) (m:=32) (z:=1348295) (w:=200341) p499x3_4 p499x4_5
private theorem p499x5_6 : Sum (page 499) 160 32 64974 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p499x6_7 : Sum (page 499) 192 32 (-878177) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p499x5_7 : Sum (page 499) 160 64 (-813203) := join (a:=160) (n:=32) (m:=32) (z:=64974) (w:=(-878177)) p499x5_6 p499x6_7
private theorem p499x3_7 : Sum (page 499) 96 128 735433 := join (a:=96) (n:=64) (m:=64) (z:=1548636) (w:=(-813203)) p499x3_5 p499x5_7
private theorem p499x0_7 : Sum (page 499) 0 224 (-807107) := join (a:=0) (n:=96) (m:=128) (z:=(-1542540)) (w:=735433) p499x0_3 p499x3_7
private theorem p499x7_8 : Sum (page 499) 224 32 969379 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p499x8_9 : Sum (page 499) 256 32 786695 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p499x7_9 : Sum (page 499) 224 64 1756074 := join (a:=224) (n:=32) (m:=32) (z:=969379) (w:=786695) p499x7_8 p499x8_9
private theorem p499x9_10 : Sum (page 499) 288 32 (-1396602) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p499x10_11 : Sum (page 499) 320 32 (-450567) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p499x9_11 : Sum (page 499) 288 64 (-1847169) := join (a:=288) (n:=32) (m:=32) (z:=(-1396602)) (w:=(-450567)) p499x9_10 p499x10_11
private theorem p499x7_11 : Sum (page 499) 224 128 (-91095) := join (a:=224) (n:=64) (m:=64) (z:=1756074) (w:=(-1847169)) p499x7_9 p499x9_11
private theorem p499x11_12 : Sum (page 499) 352 32 839412 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p499x12_13 : Sum (page 499) 384 32 641654 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p499x11_13 : Sum (page 499) 352 64 1481066 := join (a:=352) (n:=32) (m:=32) (z:=839412) (w:=641654) p499x11_12 p499x12_13
private theorem p499x13_14 : Sum (page 499) 416 32 (-20005) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p499x14_15 : Sum (page 499) 448 32 (-446265) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p499x13_15 : Sum (page 499) 416 64 (-466270) := join (a:=416) (n:=32) (m:=32) (z:=(-20005)) (w:=(-446265)) p499x13_14 p499x14_15
private theorem p499x11_15 : Sum (page 499) 352 128 1014796 := join (a:=352) (n:=64) (m:=64) (z:=1481066) (w:=(-466270)) p499x11_13 p499x13_15
private theorem p499x7_15 : Sum (page 499) 224 256 923701 := join (a:=224) (n:=128) (m:=128) (z:=(-91095)) (w:=1014796) p499x7_11 p499x11_15
private theorem p499x0_15 : Sum (page 499) 0 480 116594 := join (a:=0) (n:=224) (m:=256) (z:=(-807107)) (w:=923701) p499x0_7 p499x7_15
private theorem p499x15_16 : Sum (page 499) 480 32 (-568431) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p499x16_17 : Sum (page 499) 512 32 485914 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p499x15_17 : Sum (page 499) 480 64 (-82517) := join (a:=480) (n:=32) (m:=32) (z:=(-568431)) (w:=485914) p499x15_16 p499x16_17
private theorem p499x17_18 : Sum (page 499) 544 32 (-582690) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p499x18_19 : Sum (page 499) 576 32 (-11555) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p499x17_19 : Sum (page 499) 544 64 (-594245) := join (a:=544) (n:=32) (m:=32) (z:=(-582690)) (w:=(-11555)) p499x17_18 p499x18_19
private theorem p499x15_19 : Sum (page 499) 480 128 (-676762) := join (a:=480) (n:=64) (m:=64) (z:=(-82517)) (w:=(-594245)) p499x15_17 p499x17_19
private theorem p499x19_20 : Sum (page 499) 608 32 973696 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p499x20_21 : Sum (page 499) 640 32 85035 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p499x19_21 : Sum (page 499) 608 64 1058731 := join (a:=608) (n:=32) (m:=32) (z:=973696) (w:=85035) p499x19_20 p499x20_21
private theorem p499x21_22 : Sum (page 499) 672 32 (-121430) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p499x22_23 : Sum (page 499) 704 32 (-65466) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p499x21_23 : Sum (page 499) 672 64 (-186896) := join (a:=672) (n:=32) (m:=32) (z:=(-121430)) (w:=(-65466)) p499x21_22 p499x22_23
private theorem p499x19_23 : Sum (page 499) 608 128 871835 := join (a:=608) (n:=64) (m:=64) (z:=1058731) (w:=(-186896)) p499x19_21 p499x21_23
private theorem p499x15_23 : Sum (page 499) 480 256 195073 := join (a:=480) (n:=128) (m:=128) (z:=(-676762)) (w:=871835) p499x15_19 p499x19_23
private theorem p499x23_24 : Sum (page 499) 736 32 (-199927) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p499x24_25 : Sum (page 499) 768 32 (-283776) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p499x23_25 : Sum (page 499) 736 64 (-483703) := join (a:=736) (n:=32) (m:=32) (z:=(-199927)) (w:=(-283776)) p499x23_24 p499x24_25
private theorem p499x25_26 : Sum (page 499) 800 32 (-203706) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p499x26_27 : Sum (page 499) 832 32 112027 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p499x25_27 : Sum (page 499) 800 64 (-91679) := join (a:=800) (n:=32) (m:=32) (z:=(-203706)) (w:=112027) p499x25_26 p499x26_27
private theorem p499x23_27 : Sum (page 499) 736 128 (-575382) := join (a:=736) (n:=64) (m:=64) (z:=(-483703)) (w:=(-91679)) p499x23_25 p499x25_27
private theorem p499x27_28 : Sum (page 499) 864 32 (-170151) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p499x28_29 : Sum (page 499) 896 32 126891 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p499x27_29 : Sum (page 499) 864 64 (-43260) := join (a:=864) (n:=32) (m:=32) (z:=(-170151)) (w:=126891) p499x27_28 p499x28_29
private theorem p499x29_30 : Sum (page 499) 928 32 586244 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p499x30_31 : Sum (page 499) 960 16 154695 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p499x29_31 : Sum (page 499) 928 48 740939 := join (a:=928) (n:=32) (m:=16) (z:=586244) (w:=154695) p499x29_30 p499x30_31
private theorem p499x27_31 : Sum (page 499) 864 112 697679 := join (a:=864) (n:=64) (m:=48) (z:=(-43260)) (w:=740939) p499x27_29 p499x29_31
private theorem p499x23_31 : Sum (page 499) 736 240 122297 := join (a:=736) (n:=128) (m:=112) (z:=(-575382)) (w:=697679) p499x23_27 p499x27_31
private theorem p499x15_31 : Sum (page 499) 480 496 317370 := join (a:=480) (n:=256) (m:=240) (z:=195073) (w:=122297) p499x15_23 p499x23_31
private theorem p499x0_31 : Sum (page 499) 0 976 433964 := join (a:=0) (n:=480) (m:=496) (z:=116594) (w:=317370) p499x0_15 p499x15_31
private theorem r499 : Mixed 499 500 := rect_one (certify (K:=2005) (blocks:=976) (s:=23177) (t:=433964) (by decide +kernel) s499x0_11 p499x0_31 (by decide +kernel))
private theorem g499 : Mixed 500 503 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s503x0_1 : Sum (candidate 503) 1 192 (-1886) := checked (by decide +kernel)
private theorem s503x1_2 : Sum (candidate 503) 193 192 682 := checked (by decide +kernel)
private theorem s503x0_2 : Sum (candidate 503) 1 384 (-1204) := join (a:=1) (n:=192) (m:=192) (z:=(-1886)) (w:=682) s503x0_1 s503x1_2
private theorem s503x2_3 : Sum (candidate 503) 385 192 9000 := checked (by decide +kernel)
private theorem s503x3_4 : Sum (candidate 503) 577 192 (-11161) := checked (by decide +kernel)
private theorem s503x4_5 : Sum (candidate 503) 769 192 (-5623) := checked (by decide +kernel)
private theorem s503x3_5 : Sum (candidate 503) 577 384 (-16784) := join (a:=577) (n:=192) (m:=192) (z:=(-11161)) (w:=(-5623)) s503x3_4 s503x4_5
private theorem s503x2_5 : Sum (candidate 503) 385 576 (-7784) := join (a:=385) (n:=192) (m:=384) (z:=9000) (w:=(-16784)) s503x2_3 s503x3_5
private theorem s503x0_5 : Sum (candidate 503) 1 960 (-8988) := join (a:=1) (n:=384) (m:=576) (z:=(-1204)) (w:=(-7784)) s503x0_2 s503x2_5
private theorem s503x5_6 : Sum (candidate 503) 961 192 12613 := checked (by decide +kernel)
private theorem s503x6_7 : Sum (candidate 503) 1153 192 485 := checked (by decide +kernel)
private theorem s503x7_8 : Sum (candidate 503) 1345 192 (-13602) := checked (by decide +kernel)
private theorem s503x6_8 : Sum (candidate 503) 1153 384 (-13117) := join (a:=1153) (n:=192) (m:=192) (z:=485) (w:=(-13602)) s503x6_7 s503x7_8
private theorem s503x5_8 : Sum (candidate 503) 961 576 (-504) := join (a:=961) (n:=192) (m:=384) (z:=12613) (w:=(-13117)) s503x5_6 s503x6_8
private theorem s503x8_9 : Sum (candidate 503) 1537 192 (-13833) := checked (by decide +kernel)
private theorem s503x9_10 : Sum (candidate 503) 1729 192 36964 := checked (by decide +kernel)
private theorem s503x10_11 : Sum (candidate 503) 1921 69 9240 := checked (by decide +kernel)
private theorem s503x9_11 : Sum (candidate 503) 1729 261 46204 := join (a:=1729) (n:=192) (m:=69) (z:=36964) (w:=9240) s503x9_10 s503x10_11
private theorem s503x8_11 : Sum (candidate 503) 1537 453 32371 := join (a:=1537) (n:=192) (m:=261) (z:=(-13833)) (w:=46204) s503x8_9 s503x9_11
private theorem s503x5_11 : Sum (candidate 503) 961 1029 31867 := join (a:=961) (n:=576) (m:=453) (z:=(-504)) (w:=32371) s503x5_8 s503x8_11
private theorem s503x0_11 : Sum (candidate 503) 1 1989 22879 := join (a:=1) (n:=960) (m:=1029) (z:=(-8988)) (w:=31867) s503x0_5 s503x5_11
private theorem p503x0_1 : Sum (page 503) 0 32 1831465 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p503x1_2 : Sum (page 503) 32 32 (-1475826) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p503x2_3 : Sum (page 503) 64 32 (-1885903) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p503x1_3 : Sum (page 503) 32 64 (-3361729) := join (a:=32) (n:=32) (m:=32) (z:=(-1475826)) (w:=(-1885903)) p503x1_2 p503x2_3
private theorem p503x0_3 : Sum (page 503) 0 96 (-1530264) := join (a:=0) (n:=32) (m:=64) (z:=1831465) (w:=(-3361729)) p503x0_1 p503x1_3
private theorem p503x3_4 : Sum (page 503) 96 32 1337553 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p503x4_5 : Sum (page 503) 128 32 198654 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p503x3_5 : Sum (page 503) 96 64 1536207 := join (a:=96) (n:=32) (m:=32) (z:=1337553) (w:=198654) p503x3_4 p503x4_5
private theorem p503x5_6 : Sum (page 503) 160 32 64337 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p503x6_7 : Sum (page 503) 192 32 (-871209) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p503x5_7 : Sum (page 503) 160 64 (-806872) := join (a:=160) (n:=32) (m:=32) (z:=64337) (w:=(-871209)) p503x5_6 p503x6_7
private theorem p503x3_7 : Sum (page 503) 96 128 729335 := join (a:=96) (n:=64) (m:=64) (z:=1536207) (w:=(-806872)) p503x3_5 p503x5_7
private theorem p503x0_7 : Sum (page 503) 0 224 (-800929) := join (a:=0) (n:=96) (m:=128) (z:=(-1530264)) (w:=729335) p503x0_3 p503x3_7
private theorem p503x7_8 : Sum (page 503) 224 32 961687 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p503x8_9 : Sum (page 503) 256 32 780512 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p503x7_9 : Sum (page 503) 224 64 1742199 := join (a:=224) (n:=32) (m:=32) (z:=961687) (w:=780512) p503x7_8 p503x8_9
private theorem p503x9_10 : Sum (page 503) 288 32 (-1385448) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p503x10_11 : Sum (page 503) 320 32 (-446896) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p503x9_11 : Sum (page 503) 288 64 (-1832344) := join (a:=288) (n:=32) (m:=32) (z:=(-1385448)) (w:=(-446896)) p503x9_10 p503x10_11
private theorem p503x7_11 : Sum (page 503) 224 128 (-90145) := join (a:=224) (n:=64) (m:=64) (z:=1742199) (w:=(-1832344)) p503x7_9 p503x9_11
private theorem p503x11_12 : Sum (page 503) 352 32 832807 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p503x12_13 : Sum (page 503) 384 32 636586 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p503x11_13 : Sum (page 503) 352 64 1469393 := join (a:=352) (n:=32) (m:=32) (z:=832807) (w:=636586) p503x11_12 p503x12_13
private theorem p503x13_14 : Sum (page 503) 416 32 (-19843) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p503x14_15 : Sum (page 503) 448 32 (-442668) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p503x13_15 : Sum (page 503) 416 64 (-462511) := join (a:=416) (n:=32) (m:=32) (z:=(-19843)) (w:=(-442668)) p503x13_14 p503x14_15
private theorem p503x11_15 : Sum (page 503) 352 128 1006882 := join (a:=352) (n:=64) (m:=64) (z:=1469393) (w:=(-462511)) p503x11_13 p503x13_15
private theorem p503x7_15 : Sum (page 503) 224 256 916737 := join (a:=224) (n:=128) (m:=128) (z:=(-90145)) (w:=1006882) p503x7_11 p503x11_15
private theorem p503x0_15 : Sum (page 503) 0 480 115808 := join (a:=0) (n:=224) (m:=256) (z:=(-800929)) (w:=916737) p503x0_7 p503x7_15
private theorem p503x15_16 : Sum (page 503) 480 32 (-563879) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p503x16_17 : Sum (page 503) 512 32 482076 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p503x15_17 : Sum (page 503) 480 64 (-81803) := join (a:=480) (n:=32) (m:=32) (z:=(-563879)) (w:=482076) p503x15_16 p503x16_17
private theorem p503x17_18 : Sum (page 503) 544 32 (-578060) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p503x18_19 : Sum (page 503) 576 32 (-11395) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p503x17_19 : Sum (page 503) 544 64 (-589455) := join (a:=544) (n:=32) (m:=32) (z:=(-578060)) (w:=(-11395)) p503x17_18 p503x18_19
private theorem p503x15_19 : Sum (page 503) 480 128 (-671258) := join (a:=480) (n:=64) (m:=64) (z:=(-81803)) (w:=(-589455)) p503x15_17 p503x17_19
private theorem p503x19_20 : Sum (page 503) 608 32 965983 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p503x20_21 : Sum (page 503) 640 32 84402 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p503x19_21 : Sum (page 503) 608 64 1050385 := join (a:=608) (n:=32) (m:=32) (z:=965983) (w:=84402) p503x19_20 p503x20_21
private theorem p503x21_22 : Sum (page 503) 672 32 (-120480) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p503x22_23 : Sum (page 503) 704 32 (-65044) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p503x21_23 : Sum (page 503) 672 64 (-185524) := join (a:=672) (n:=32) (m:=32) (z:=(-120480)) (w:=(-65044)) p503x21_22 p503x22_23
private theorem p503x19_23 : Sum (page 503) 608 128 864861 := join (a:=608) (n:=64) (m:=64) (z:=1050385) (w:=(-185524)) p503x19_21 p503x21_23
private theorem p503x15_23 : Sum (page 503) 480 256 193603 := join (a:=480) (n:=128) (m:=128) (z:=(-671258)) (w:=864861) p503x15_19 p503x19_23
private theorem p503x23_24 : Sum (page 503) 736 32 (-198440) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p503x24_25 : Sum (page 503) 768 32 (-281577) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p503x23_25 : Sum (page 503) 736 64 (-480017) := join (a:=736) (n:=32) (m:=32) (z:=(-198440)) (w:=(-281577)) p503x23_24 p503x24_25
private theorem p503x25_26 : Sum (page 503) 800 32 (-202068) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p503x26_27 : Sum (page 503) 832 32 111126 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p503x25_27 : Sum (page 503) 800 64 (-90942) := join (a:=800) (n:=32) (m:=32) (z:=(-202068)) (w:=111126) p503x25_26 p503x26_27
private theorem p503x23_27 : Sum (page 503) 736 128 (-570959) := join (a:=736) (n:=64) (m:=64) (z:=(-480017)) (w:=(-90942)) p503x23_25 p503x25_27
private theorem p503x27_28 : Sum (page 503) 864 32 (-168767) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p503x28_29 : Sum (page 503) 896 32 125830 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p503x27_29 : Sum (page 503) 864 64 (-42937) := join (a:=864) (n:=32) (m:=32) (z:=(-168767)) (w:=125830) p503x27_28 p503x28_29
private theorem p503x29_30 : Sum (page 503) 928 32 581614 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p503x30_31 : Sum (page 503) 960 16 153485 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p503x29_31 : Sum (page 503) 928 48 735099 := join (a:=928) (n:=32) (m:=16) (z:=581614) (w:=153485) p503x29_30 p503x30_31
private theorem p503x27_31 : Sum (page 503) 864 112 692162 := join (a:=864) (n:=64) (m:=48) (z:=(-42937)) (w:=735099) p503x27_29 p503x29_31
private theorem p503x23_31 : Sum (page 503) 736 240 121203 := join (a:=736) (n:=128) (m:=112) (z:=(-570959)) (w:=692162) p503x23_27 p503x27_31
private theorem p503x15_31 : Sum (page 503) 480 496 314806 := join (a:=480) (n:=256) (m:=240) (z:=193603) (w:=121203) p503x15_23 p503x23_31
private theorem p503x0_31 : Sum (page 503) 0 976 430614 := join (a:=0) (n:=480) (m:=496) (z:=115808) (w:=314806) p503x0_15 p503x15_31
private theorem r503 : Mixed 503 504 := rect_one (certify (K:=1989) (blocks:=976) (s:=22879) (t:=430614) (by decide +kernel) s503x0_11 p503x0_31 (by decide +kernel))
private theorem g503 : Mixed 504 509 := from_sparse (skip_interval (n:=5) (w:=0x4018080a08) (by decide +kernel))
private theorem s509x0_1 : Sum (candidate 509) 1 192 878 := checked (by decide +kernel)
private theorem s509x1_2 : Sum (candidate 509) 193 192 (-4165) := checked (by decide +kernel)
private theorem s509x0_2 : Sum (candidate 509) 1 384 (-3287) := join (a:=1) (n:=192) (m:=192) (z:=878) (w:=(-4165)) s509x0_1 s509x1_2
private theorem s509x2_3 : Sum (candidate 509) 385 192 8425 := checked (by decide +kernel)
private theorem s509x3_4 : Sum (candidate 509) 577 192 (-6161) := checked (by decide +kernel)
private theorem s509x4_5 : Sum (candidate 509) 769 192 (-10896) := checked (by decide +kernel)
private theorem s509x3_5 : Sum (candidate 509) 577 384 (-17057) := join (a:=577) (n:=192) (m:=192) (z:=(-6161)) (w:=(-10896)) s509x3_4 s509x4_5
private theorem s509x2_5 : Sum (candidate 509) 385 576 (-8632) := join (a:=385) (n:=192) (m:=384) (z:=8425) (w:=(-17057)) s509x2_3 s509x3_5
private theorem s509x0_5 : Sum (candidate 509) 1 960 (-11919) := join (a:=1) (n:=384) (m:=576) (z:=(-3287)) (w:=(-8632)) s509x0_2 s509x2_5
private theorem s509x5_6 : Sum (candidate 509) 961 192 17216 := checked (by decide +kernel)
private theorem s509x6_7 : Sum (candidate 509) 1153 192 (-1928) := checked (by decide +kernel)
private theorem s509x7_8 : Sum (candidate 509) 1345 192 (-15669) := checked (by decide +kernel)
private theorem s509x6_8 : Sum (candidate 509) 1153 384 (-17597) := join (a:=1153) (n:=192) (m:=192) (z:=(-1928)) (w:=(-15669)) s509x6_7 s509x7_8
private theorem s509x5_8 : Sum (candidate 509) 961 576 (-381) := join (a:=961) (n:=192) (m:=384) (z:=17216) (w:=(-17597)) s509x5_6 s509x6_8
private theorem s509x8_9 : Sum (candidate 509) 1537 192 (-10494) := checked (by decide +kernel)
private theorem s509x9_10 : Sum (candidate 509) 1729 192 38315 := checked (by decide +kernel)
private theorem s509x10_11 : Sum (candidate 509) 1921 45 7070 := checked (by decide +kernel)
private theorem s509x9_11 : Sum (candidate 509) 1729 237 45385 := join (a:=1729) (n:=192) (m:=45) (z:=38315) (w:=7070) s509x9_10 s509x10_11
private theorem s509x8_11 : Sum (candidate 509) 1537 429 34891 := join (a:=1537) (n:=192) (m:=237) (z:=(-10494)) (w:=45385) s509x8_9 s509x9_11
private theorem s509x5_11 : Sum (candidate 509) 961 1005 34510 := join (a:=961) (n:=576) (m:=429) (z:=(-381)) (w:=34891) s509x5_8 s509x8_11
private theorem s509x0_11 : Sum (candidate 509) 1 1965 22591 := join (a:=1) (n:=960) (m:=1005) (z:=(-11919)) (w:=34510) s509x0_5 s509x5_11
private theorem p509x0_1 : Sum (page 509) 0 32 1809810 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p509x1_2 : Sum (page 509) 32 32 (-1458433) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p509x2_3 : Sum (page 509) 64 32 (-1863581) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p509x1_3 : Sum (page 509) 32 64 (-3322014) := join (a:=32) (n:=32) (m:=32) (z:=(-1458433)) (w:=(-1863581)) p509x1_2 p509x2_3
private theorem p509x0_3 : Sum (page 509) 0 96 (-1512204) := join (a:=0) (n:=32) (m:=64) (z:=1809810) (w:=(-3322014)) p509x0_1 p509x1_3
private theorem p509x3_4 : Sum (page 509) 96 32 1321789 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p509x4_5 : Sum (page 509) 128 32 196397 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p509x3_5 : Sum (page 509) 96 64 1518186 := join (a:=96) (n:=32) (m:=32) (z:=1321789) (w:=196397) p509x3_4 p509x4_5
private theorem p509x5_6 : Sum (page 509) 160 32 63596 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p509x6_7 : Sum (page 509) 192 32 (-860957) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p509x5_7 : Sum (page 509) 160 64 (-797361) := join (a:=160) (n:=32) (m:=32) (z:=63596) (w:=(-860957)) p509x5_6 p509x6_7
private theorem p509x3_7 : Sum (page 509) 96 128 720825 := join (a:=96) (n:=64) (m:=64) (z:=1518186) (w:=(-797361)) p509x3_5 p509x5_7
private theorem p509x0_7 : Sum (page 509) 0 224 (-791379) := join (a:=0) (n:=96) (m:=128) (z:=(-1512204)) (w:=720825) p509x0_3 p509x3_7
private theorem p509x7_8 : Sum (page 509) 224 32 950358 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p509x8_9 : Sum (page 509) 256 32 771301 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p509x7_9 : Sum (page 509) 224 64 1721659 := join (a:=224) (n:=32) (m:=32) (z:=950358) (w:=771301) p509x7_8 p509x8_9
private theorem p509x9_10 : Sum (page 509) 288 32 (-1369171) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p509x10_11 : Sum (page 509) 320 32 (-441672) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p509x9_11 : Sum (page 509) 288 64 (-1810843) := join (a:=288) (n:=32) (m:=32) (z:=(-1369171)) (w:=(-441672)) p509x9_10 p509x10_11
private theorem p509x7_11 : Sum (page 509) 224 128 (-89184) := join (a:=224) (n:=64) (m:=64) (z:=1721659) (w:=(-1810843)) p509x7_9 p509x9_11
private theorem p509x11_12 : Sum (page 509) 352 32 822866 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p509x12_13 : Sum (page 509) 384 32 629059 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p509x11_13 : Sum (page 509) 352 64 1451925 := join (a:=352) (n:=32) (m:=32) (z:=822866) (w:=629059) p509x11_12 p509x12_13
private theorem p509x13_14 : Sum (page 509) 416 32 (-19584) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p509x14_15 : Sum (page 509) 448 32 (-437566) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p509x13_15 : Sum (page 509) 416 64 (-457150) := join (a:=416) (n:=32) (m:=32) (z:=(-19584)) (w:=(-437566)) p509x13_14 p509x14_15
private theorem p509x11_15 : Sum (page 509) 352 128 994775 := join (a:=352) (n:=64) (m:=64) (z:=1451925) (w:=(-457150)) p509x11_13 p509x13_15
private theorem p509x7_15 : Sum (page 509) 224 256 905591 := join (a:=224) (n:=128) (m:=128) (z:=(-89184)) (w:=994775) p509x7_11 p509x11_15
private theorem p509x0_15 : Sum (page 509) 0 480 114212 := join (a:=0) (n:=224) (m:=256) (z:=(-791379)) (w:=905591) p509x0_7 p509x7_15
private theorem p509x15_16 : Sum (page 509) 480 32 (-557310) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p509x16_17 : Sum (page 509) 512 32 476347 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p509x15_17 : Sum (page 509) 480 64 (-80963) := join (a:=480) (n:=32) (m:=32) (z:=(-557310)) (w:=476347) p509x15_16 p509x16_17
private theorem p509x17_18 : Sum (page 509) 544 32 (-571227) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p509x18_19 : Sum (page 509) 576 32 (-11267) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p509x17_19 : Sum (page 509) 544 64 (-582494) := join (a:=544) (n:=32) (m:=32) (z:=(-571227)) (w:=(-11267)) p509x17_18 p509x18_19
private theorem p509x15_19 : Sum (page 509) 480 128 (-663457) := join (a:=480) (n:=64) (m:=64) (z:=(-80963)) (w:=(-582494)) p509x15_17 p509x17_19
private theorem p509x19_20 : Sum (page 509) 608 32 954596 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p509x20_21 : Sum (page 509) 640 32 83404 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p509x19_21 : Sum (page 509) 608 64 1038000 := join (a:=608) (n:=32) (m:=32) (z:=954596) (w:=83404) p509x19_20 p509x20_21
private theorem p509x21_22 : Sum (page 509) 672 32 (-119022) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p509x22_23 : Sum (page 509) 704 32 (-64188) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p509x21_23 : Sum (page 509) 672 64 (-183210) := join (a:=672) (n:=32) (m:=32) (z:=(-119022)) (w:=(-64188)) p509x21_22 p509x22_23
private theorem p509x19_23 : Sum (page 509) 608 128 854790 := join (a:=608) (n:=64) (m:=64) (z:=1038000) (w:=(-183210)) p509x19_21 p509x21_23
private theorem p509x15_23 : Sum (page 509) 480 256 191333 := join (a:=480) (n:=128) (m:=128) (z:=(-663457)) (w:=854790) p509x15_19 p509x19_23
private theorem p509x23_24 : Sum (page 509) 736 32 (-196011) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p509x24_25 : Sum (page 509) 768 32 (-278171) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p509x23_25 : Sum (page 509) 736 64 (-474182) := join (a:=736) (n:=32) (m:=32) (z:=(-196011)) (w:=(-278171)) p509x23_24 p509x24_25
private theorem p509x25_26 : Sum (page 509) 800 32 (-199729) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p509x26_27 : Sum (page 509) 832 32 109825 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p509x25_27 : Sum (page 509) 800 64 (-89904) := join (a:=800) (n:=32) (m:=32) (z:=(-199729)) (w:=109825) p509x25_26 p509x26_27
private theorem p509x23_27 : Sum (page 509) 736 128 (-564086) := join (a:=736) (n:=64) (m:=64) (z:=(-474182)) (w:=(-89904)) p509x23_25 p509x25_27
private theorem p509x27_28 : Sum (page 509) 864 32 (-166846) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p509x28_29 : Sum (page 509) 896 32 124355 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p509x27_29 : Sum (page 509) 864 64 (-42491) := join (a:=864) (n:=32) (m:=32) (z:=(-166846)) (w:=124355) p509x27_28 p509x28_29
private theorem p509x29_30 : Sum (page 509) 928 32 574763 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p509x30_31 : Sum (page 509) 960 16 151699 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p509x29_31 : Sum (page 509) 928 48 726462 := join (a:=928) (n:=32) (m:=16) (z:=574763) (w:=151699) p509x29_30 p509x30_31
private theorem p509x27_31 : Sum (page 509) 864 112 683971 := join (a:=864) (n:=64) (m:=48) (z:=(-42491)) (w:=726462) p509x27_29 p509x29_31
private theorem p509x23_31 : Sum (page 509) 736 240 119885 := join (a:=736) (n:=128) (m:=112) (z:=(-564086)) (w:=683971) p509x23_27 p509x27_31
private theorem p509x15_31 : Sum (page 509) 480 496 311218 := join (a:=480) (n:=256) (m:=240) (z:=191333) (w:=119885) p509x15_23 p509x23_31
private theorem p509x0_31 : Sum (page 509) 0 976 425430 := join (a:=0) (n:=480) (m:=496) (z:=114212) (w:=311218) p509x0_15 p509x15_31
private theorem r509 : Mixed 509 510 := rect_one (certify (K:=1965) (blocks:=976) (s:=22591) (t:=425430) (by decide +kernel) s509x0_11 p509x0_31 (by decide +kernel))
private theorem g509 : Mixed 510 512 := from_sparse (skip_interval (n:=2) (w:=0xe02) (by decide +kernel))
private theorem s512x0_1 : Sum (candidate 512) 1 192 1129 := checked (by decide +kernel)
private theorem s512x1_2 : Sum (candidate 512) 193 192 (-5969) := checked (by decide +kernel)
private theorem s512x0_2 : Sum (candidate 512) 1 384 (-4840) := join (a:=1) (n:=192) (m:=192) (z:=1129) (w:=(-5969)) s512x0_1 s512x1_2
private theorem s512x2_3 : Sum (candidate 512) 385 192 8219 := checked (by decide +kernel)
private theorem s512x3_4 : Sum (candidate 512) 577 192 (-2964) := checked (by decide +kernel)
private theorem s512x4_5 : Sum (candidate 512) 769 192 (-14643) := checked (by decide +kernel)
private theorem s512x3_5 : Sum (candidate 512) 577 384 (-17607) := join (a:=577) (n:=192) (m:=192) (z:=(-2964)) (w:=(-14643)) s512x3_4 s512x4_5
private theorem s512x2_5 : Sum (candidate 512) 385 576 (-9388) := join (a:=385) (n:=192) (m:=384) (z:=8219) (w:=(-17607)) s512x2_3 s512x3_5
private theorem s512x0_5 : Sum (candidate 512) 1 960 (-14228) := join (a:=1) (n:=384) (m:=576) (z:=(-4840)) (w:=(-9388)) s512x0_2 s512x2_5
private theorem s512x5_6 : Sum (candidate 512) 961 192 20025 := checked (by decide +kernel)
private theorem s512x6_7 : Sum (candidate 512) 1153 192 (-3261) := checked (by decide +kernel)
private theorem s512x7_8 : Sum (candidate 512) 1345 192 (-16133) := checked (by decide +kernel)
private theorem s512x6_8 : Sum (candidate 512) 1153 384 (-19394) := join (a:=1153) (n:=192) (m:=192) (z:=(-3261)) (w:=(-16133)) s512x6_7 s512x7_8
private theorem s512x5_8 : Sum (candidate 512) 961 576 631 := join (a:=961) (n:=192) (m:=384) (z:=20025) (w:=(-19394)) s512x5_6 s512x6_8
private theorem s512x8_9 : Sum (candidate 512) 1537 192 (-9078) := checked (by decide +kernel)
private theorem s512x9_10 : Sum (candidate 512) 1729 192 39237 := checked (by decide +kernel)
private theorem s512x10_11 : Sum (candidate 512) 1921 34 6012 := checked (by decide +kernel)
private theorem s512x9_11 : Sum (candidate 512) 1729 226 45249 := join (a:=1729) (n:=192) (m:=34) (z:=39237) (w:=6012) s512x9_10 s512x10_11
private theorem s512x8_11 : Sum (candidate 512) 1537 418 36171 := join (a:=1537) (n:=192) (m:=226) (z:=(-9078)) (w:=45249) s512x8_9 s512x9_11
private theorem s512x5_11 : Sum (candidate 512) 961 994 36802 := join (a:=961) (n:=576) (m:=418) (z:=631) (w:=36171) s512x5_8 s512x8_11
private theorem s512x0_11 : Sum (candidate 512) 1 1954 22574 := join (a:=1) (n:=960) (m:=994) (z:=(-14228)) (w:=36802) s512x0_5 s512x5_11
private theorem p512x0_1 : Sum (page 512) 0 32 1799262 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p512x1_2 : Sum (page 512) 32 32 (-1449894) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p512x2_3 : Sum (page 512) 64 32 (-1852697) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p512x1_3 : Sum (page 512) 32 64 (-3302591) := join (a:=32) (n:=32) (m:=32) (z:=(-1449894)) (w:=(-1852697)) p512x1_2 p512x2_3
private theorem p512x0_3 : Sum (page 512) 0 96 (-1503329) := join (a:=0) (n:=32) (m:=64) (z:=1799262) (w:=(-3302591)) p512x0_1 p512x1_3
private theorem p512x3_4 : Sum (page 512) 96 32 1314045 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p512x4_5 : Sum (page 512) 128 32 195246 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p512x3_5 : Sum (page 512) 96 64 1509291 := join (a:=96) (n:=32) (m:=32) (z:=1314045) (w:=195246) p512x3_4 p512x4_5
private theorem p512x5_6 : Sum (page 512) 160 32 63243 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p512x6_7 : Sum (page 512) 192 32 (-856017) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p512x5_7 : Sum (page 512) 160 64 (-792774) := join (a:=160) (n:=32) (m:=32) (z:=63243) (w:=(-856017)) p512x5_6 p512x6_7
private theorem p512x3_7 : Sum (page 512) 96 128 716517 := join (a:=96) (n:=64) (m:=64) (z:=1509291) (w:=(-792774)) p512x3_5 p512x5_7
private theorem p512x0_7 : Sum (page 512) 0 224 (-786812) := join (a:=0) (n:=96) (m:=128) (z:=(-1503329)) (w:=716517) p512x0_3 p512x3_7
private theorem p512x7_8 : Sum (page 512) 224 32 944837 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p512x8_9 : Sum (page 512) 256 32 766752 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p512x7_9 : Sum (page 512) 224 64 1711589 := join (a:=224) (n:=32) (m:=32) (z:=944837) (w:=766752) p512x7_8 p512x8_9
private theorem p512x9_10 : Sum (page 512) 288 32 (-1361160) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p512x10_11 : Sum (page 512) 320 32 (-439051) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p512x9_11 : Sum (page 512) 288 64 (-1800211) := join (a:=288) (n:=32) (m:=32) (z:=(-1361160)) (w:=(-439051)) p512x9_10 p512x10_11
private theorem p512x7_11 : Sum (page 512) 224 128 (-88622) := join (a:=224) (n:=64) (m:=64) (z:=1711589) (w:=(-1800211)) p512x7_9 p512x9_11
private theorem p512x11_12 : Sum (page 512) 352 32 818049 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p512x12_13 : Sum (page 512) 384 32 625318 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p512x11_13 : Sum (page 512) 352 64 1443367 := join (a:=352) (n:=32) (m:=32) (z:=818049) (w:=625318) p512x11_12 p512x12_13
private theorem p512x13_14 : Sum (page 512) 416 32 (-19420) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p512x14_15 : Sum (page 512) 448 32 (-434936) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p512x13_15 : Sum (page 512) 416 64 (-454356) := join (a:=416) (n:=32) (m:=32) (z:=(-19420)) (w:=(-434936)) p512x13_14 p512x14_15
private theorem p512x11_15 : Sum (page 512) 352 128 989011 := join (a:=352) (n:=64) (m:=64) (z:=1443367) (w:=(-454356)) p512x11_13 p512x13_15
private theorem p512x7_15 : Sum (page 512) 224 256 900389 := join (a:=224) (n:=128) (m:=128) (z:=(-88622)) (w:=989011) p512x7_11 p512x11_15
private theorem p512x0_15 : Sum (page 512) 0 480 113577 := join (a:=0) (n:=224) (m:=256) (z:=(-786812)) (w:=900389) p512x0_7 p512x7_15
private theorem p512x15_16 : Sum (page 512) 480 32 (-554036) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p512x16_17 : Sum (page 512) 512 32 473539 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p512x15_17 : Sum (page 512) 480 64 (-80497) := join (a:=480) (n:=32) (m:=32) (z:=(-554036)) (w:=473539) p512x15_16 p512x16_17
private theorem p512x17_18 : Sum (page 512) 544 32 (-567849) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p512x18_19 : Sum (page 512) 576 32 (-11230) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p512x17_19 : Sum (page 512) 544 64 (-579079) := join (a:=544) (n:=32) (m:=32) (z:=(-567849)) (w:=(-11230)) p512x17_18 p512x18_19
private theorem p512x15_19 : Sum (page 512) 480 128 (-659576) := join (a:=480) (n:=64) (m:=64) (z:=(-80497)) (w:=(-579079)) p512x15_17 p512x17_19
private theorem p512x19_20 : Sum (page 512) 608 32 949002 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p512x20_21 : Sum (page 512) 640 32 82973 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p512x19_21 : Sum (page 512) 608 64 1031975 := join (a:=608) (n:=32) (m:=32) (z:=949002) (w:=82973) p512x19_20 p512x20_21
private theorem p512x21_22 : Sum (page 512) 672 32 (-118371) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p512x22_23 : Sum (page 512) 704 32 (-63843) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p512x21_23 : Sum (page 512) 672 64 (-182214) := join (a:=672) (n:=32) (m:=32) (z:=(-118371)) (w:=(-63843)) p512x21_22 p512x22_23
private theorem p512x19_23 : Sum (page 512) 608 128 849761 := join (a:=608) (n:=64) (m:=64) (z:=1031975) (w:=(-182214)) p512x19_21 p512x21_23
private theorem p512x15_23 : Sum (page 512) 480 256 190185 := join (a:=480) (n:=128) (m:=128) (z:=(-659576)) (w:=849761) p512x15_19 p512x19_23
private theorem p512x23_24 : Sum (page 512) 736 32 (-194964) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p512x24_25 : Sum (page 512) 768 32 (-276591) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p512x23_25 : Sum (page 512) 736 64 (-471555) := join (a:=736) (n:=32) (m:=32) (z:=(-194964)) (w:=(-276591)) p512x23_24 p512x24_25
private theorem p512x25_26 : Sum (page 512) 800 32 (-198525) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p512x26_27 : Sum (page 512) 832 32 109184 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p512x25_27 : Sum (page 512) 800 64 (-89341) := join (a:=800) (n:=32) (m:=32) (z:=(-198525)) (w:=109184) p512x25_26 p512x26_27
private theorem p512x23_27 : Sum (page 512) 736 128 (-560896) := join (a:=736) (n:=64) (m:=64) (z:=(-471555)) (w:=(-89341)) p512x23_25 p512x25_27
private theorem p512x27_28 : Sum (page 512) 864 32 (-165771) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p512x28_29 : Sum (page 512) 896 32 123645 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p512x27_29 : Sum (page 512) 864 64 (-42126) := join (a:=864) (n:=32) (m:=32) (z:=(-165771)) (w:=123645) p512x27_28 p512x28_29
private theorem p512x29_30 : Sum (page 512) 928 32 571348 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p512x30_31 : Sum (page 512) 960 16 150851 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p512x29_31 : Sum (page 512) 928 48 722199 := join (a:=928) (n:=32) (m:=16) (z:=571348) (w:=150851) p512x29_30 p512x30_31
private theorem p512x27_31 : Sum (page 512) 864 112 680073 := join (a:=864) (n:=64) (m:=48) (z:=(-42126)) (w:=722199) p512x27_29 p512x29_31
private theorem p512x23_31 : Sum (page 512) 736 240 119177 := join (a:=736) (n:=128) (m:=112) (z:=(-560896)) (w:=680073) p512x23_27 p512x27_31
private theorem p512x15_31 : Sum (page 512) 480 496 309362 := join (a:=480) (n:=256) (m:=240) (z:=190185) (w:=119177) p512x15_23 p512x23_31
private theorem p512x0_31 : Sum (page 512) 0 976 422939 := join (a:=0) (n:=480) (m:=496) (z:=113577) (w:=309362) p512x0_15 p512x15_31
private theorem r512 : Mixed 512 513 := rect_one (certify (K:=1954) (blocks:=976) (s:=22574) (t:=422939) (by decide +kernel) s512x0_11 p512x0_31 (by decide +kernel))
private theorem g512 : Mixed 513 521 := from_sparse (skip_interval (n:=8) (w:=0x400c040b020140413) (by decide +kernel))
private theorem s521x0_1 : Sum (candidate 521) 1 192 4922 := checked (by decide +kernel)
private theorem s521x1_2 : Sum (candidate 521) 193 192 (-13849) := checked (by decide +kernel)
private theorem s521x0_2 : Sum (candidate 521) 1 384 (-8927) := join (a:=1) (n:=192) (m:=192) (z:=4922) (w:=(-13849)) s521x0_1 s521x1_2
private theorem s521x2_3 : Sum (candidate 521) 385 192 9269 := checked (by decide +kernel)
private theorem s521x3_4 : Sum (candidate 521) 577 192 4951 := checked (by decide +kernel)
private theorem s521x4_5 : Sum (candidate 521) 769 192 (-24419) := checked (by decide +kernel)
private theorem s521x3_5 : Sum (candidate 521) 577 384 (-19468) := join (a:=577) (n:=192) (m:=192) (z:=4951) (w:=(-24419)) s521x3_4 s521x4_5
private theorem s521x2_5 : Sum (candidate 521) 385 576 (-10199) := join (a:=385) (n:=192) (m:=384) (z:=9269) (w:=(-19468)) s521x2_3 s521x3_5
private theorem s521x0_5 : Sum (candidate 521) 1 960 (-19126) := join (a:=1) (n:=384) (m:=576) (z:=(-8927)) (w:=(-10199)) s521x0_2 s521x2_5
private theorem s521x5_6 : Sum (candidate 521) 961 192 27899 := checked (by decide +kernel)
private theorem s521x6_7 : Sum (candidate 521) 1153 192 (-7158) := checked (by decide +kernel)
private theorem s521x5_7 : Sum (candidate 521) 961 384 20741 := join (a:=961) (n:=192) (m:=192) (z:=27899) (w:=(-7158)) s521x5_6 s521x6_7
private theorem s521x7_8 : Sum (candidate 521) 1345 192 (-17755) := checked (by decide +kernel)
private theorem s521x8_9 : Sum (candidate 521) 1537 192 (-4953) := checked (by decide +kernel)
private theorem s521x9_10 : Sum (candidate 521) 1729 192 43363 := checked (by decide +kernel)
private theorem s521x8_10 : Sum (candidate 521) 1537 384 38410 := join (a:=1537) (n:=192) (m:=192) (z:=(-4953)) (w:=43363) s521x8_9 s521x9_10
private theorem s521x7_10 : Sum (candidate 521) 1345 576 20655 := join (a:=1345) (n:=192) (m:=384) (z:=(-17755)) (w:=38410) s521x7_8 s521x8_10
private theorem s521x5_10 : Sum (candidate 521) 961 960 41396 := join (a:=961) (n:=384) (m:=576) (z:=20741) (w:=20655) s521x5_7 s521x7_10
private theorem s521x0_10 : Sum (candidate 521) 1 1920 22270 := join (a:=1) (n:=960) (m:=960) (z:=(-19126)) (w:=41396) s521x0_5 s521x5_10
private theorem p521x0_1 : Sum (page 521) 0 32 1768182 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p521x1_2 : Sum (page 521) 32 32 (-1424842) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p521x2_3 : Sum (page 521) 64 32 (-1820716) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p521x1_3 : Sum (page 521) 32 64 (-3245558) := join (a:=32) (n:=32) (m:=32) (z:=(-1424842)) (w:=(-1820716)) p521x1_2 p521x2_3
private theorem p521x0_3 : Sum (page 521) 0 96 (-1477376) := join (a:=0) (n:=32) (m:=64) (z:=1768182) (w:=(-3245558)) p521x0_1 p521x1_3
private theorem p521x3_4 : Sum (page 521) 96 32 1291425 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p521x4_5 : Sum (page 521) 128 32 191891 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p521x3_5 : Sum (page 521) 96 64 1483316 := join (a:=96) (n:=32) (m:=32) (z:=1291425) (w:=191891) p521x3_4 p521x4_5
private theorem p521x5_6 : Sum (page 521) 160 32 62125 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p521x6_7 : Sum (page 521) 192 32 (-841163) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p521x5_7 : Sum (page 521) 160 64 (-779038) := join (a:=160) (n:=32) (m:=32) (z:=62125) (w:=(-841163)) p521x5_6 p521x6_7
private theorem p521x3_7 : Sum (page 521) 96 128 704278 := join (a:=96) (n:=64) (m:=64) (z:=1483316) (w:=(-779038)) p521x3_5 p521x5_7
private theorem p521x0_7 : Sum (page 521) 0 224 (-773098) := join (a:=0) (n:=96) (m:=128) (z:=(-1477376)) (w:=704278) p521x0_3 p521x3_7
private theorem p521x7_8 : Sum (page 521) 224 32 928418 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p521x8_9 : Sum (page 521) 256 32 753537 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p521x7_9 : Sum (page 521) 224 64 1681955 := join (a:=224) (n:=32) (m:=32) (z:=928418) (w:=753537) p521x7_8 p521x8_9
private theorem p521x9_10 : Sum (page 521) 288 32 (-1337702) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p521x10_11 : Sum (page 521) 320 32 (-431500) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p521x9_11 : Sum (page 521) 288 64 (-1769202) := join (a:=288) (n:=32) (m:=32) (z:=(-1337702)) (w:=(-431500)) p521x9_10 p521x10_11
private theorem p521x7_11 : Sum (page 521) 224 128 (-87247) := join (a:=224) (n:=64) (m:=64) (z:=1681955) (w:=(-1769202)) p521x7_9 p521x9_11
private theorem p521x11_12 : Sum (page 521) 352 32 803999 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p521x12_13 : Sum (page 521) 384 32 614570 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p521x11_13 : Sum (page 521) 352 64 1418569 := join (a:=352) (n:=32) (m:=32) (z:=803999) (w:=614570) p521x11_12 p521x12_13
private theorem p521x13_14 : Sum (page 521) 416 32 (-19054) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p521x14_15 : Sum (page 521) 448 32 (-427460) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p521x13_15 : Sum (page 521) 416 64 (-446514) := join (a:=416) (n:=32) (m:=32) (z:=(-19054)) (w:=(-427460)) p521x13_14 p521x14_15
private theorem p521x11_15 : Sum (page 521) 352 128 972055 := join (a:=352) (n:=64) (m:=64) (z:=1418569) (w:=(-446514)) p521x11_13 p521x13_15
private theorem p521x7_15 : Sum (page 521) 224 256 884808 := join (a:=224) (n:=128) (m:=128) (z:=(-87247)) (w:=972055) p521x7_11 p521x11_15
private theorem p521x0_15 : Sum (page 521) 0 480 111710 := join (a:=0) (n:=224) (m:=256) (z:=(-773098)) (w:=884808) p521x0_7 p521x7_15
private theorem p521x15_16 : Sum (page 521) 480 32 (-544482) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p521x16_17 : Sum (page 521) 512 32 465413 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p521x15_17 : Sum (page 521) 480 64 (-79069) := join (a:=480) (n:=32) (m:=32) (z:=(-544482)) (w:=465413) p521x15_16 p521x16_17
private theorem p521x17_18 : Sum (page 521) 544 32 (-558151) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p521x18_19 : Sum (page 521) 576 32 (-11028) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p521x17_19 : Sum (page 521) 544 64 (-569179) := join (a:=544) (n:=32) (m:=32) (z:=(-558151)) (w:=(-11028)) p521x17_18 p521x18_19
private theorem p521x15_19 : Sum (page 521) 480 128 (-648248) := join (a:=480) (n:=64) (m:=64) (z:=(-79069)) (w:=(-569179)) p521x15_17 p521x17_19
private theorem p521x19_20 : Sum (page 521) 608 32 932587 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p521x20_21 : Sum (page 521) 640 32 81422 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p521x19_21 : Sum (page 521) 608 64 1014009 := join (a:=608) (n:=32) (m:=32) (z:=932587) (w:=81422) p521x19_20 p521x20_21
private theorem p521x21_22 : Sum (page 521) 672 32 (-116352) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p521x22_23 : Sum (page 521) 704 32 (-62780) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p521x21_23 : Sum (page 521) 672 64 (-179132) := join (a:=672) (n:=32) (m:=32) (z:=(-116352)) (w:=(-62780)) p521x21_22 p521x22_23
private theorem p521x19_23 : Sum (page 521) 608 128 834877 := join (a:=608) (n:=64) (m:=64) (z:=1014009) (w:=(-179132)) p521x19_21 p521x21_23
private theorem p521x15_23 : Sum (page 521) 480 256 186629 := join (a:=480) (n:=128) (m:=128) (z:=(-648248)) (w:=834877) p521x15_19 p521x19_23
private theorem p521x23_24 : Sum (page 521) 736 32 (-191469) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p521x24_25 : Sum (page 521) 768 32 (-271852) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p521x23_25 : Sum (page 521) 736 64 (-463321) := join (a:=736) (n:=32) (m:=32) (z:=(-191469)) (w:=(-271852)) p521x23_24 p521x24_25
private theorem p521x25_26 : Sum (page 521) 800 32 (-195050) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p521x26_27 : Sum (page 521) 832 32 107289 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p521x25_27 : Sum (page 521) 800 64 (-87761) := join (a:=800) (n:=32) (m:=32) (z:=(-195050)) (w:=107289) p521x25_26 p521x26_27
private theorem p521x23_27 : Sum (page 521) 736 128 (-551082) := join (a:=736) (n:=64) (m:=64) (z:=(-463321)) (w:=(-87761)) p521x23_25 p521x25_27
private theorem p521x27_28 : Sum (page 521) 864 32 (-162929) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p521x28_29 : Sum (page 521) 896 32 121465 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p521x27_29 : Sum (page 521) 864 64 (-41464) := join (a:=864) (n:=32) (m:=32) (z:=(-162929)) (w:=121465) p521x27_28 p521x28_29
private theorem p521x29_30 : Sum (page 521) 928 32 561501 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p521x30_31 : Sum (page 521) 960 16 148197 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p521x29_31 : Sum (page 521) 928 48 709698 := join (a:=928) (n:=32) (m:=16) (z:=561501) (w:=148197) p521x29_30 p521x30_31
private theorem p521x27_31 : Sum (page 521) 864 112 668234 := join (a:=864) (n:=64) (m:=48) (z:=(-41464)) (w:=709698) p521x27_29 p521x29_31
private theorem p521x23_31 : Sum (page 521) 736 240 117152 := join (a:=736) (n:=128) (m:=112) (z:=(-551082)) (w:=668234) p521x23_27 p521x27_31
private theorem p521x15_31 : Sum (page 521) 480 496 303781 := join (a:=480) (n:=256) (m:=240) (z:=186629) (w:=117152) p521x15_23 p521x23_31
private theorem p521x0_31 : Sum (page 521) 0 976 415491 := join (a:=0) (n:=480) (m:=496) (z:=111710) (w:=303781) p521x0_15 p521x15_31
private theorem r521 : Mixed 521 522 := rect_one (certify (K:=1920) (blocks:=976) (s:=22270) (t:=415491) (by decide +kernel) s521x0_10 p521x0_31 (by decide +kernel))
private theorem g521 : Mixed 522 523 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s523x0_1 : Sum (candidate 523) 1 192 6081 := checked (by decide +kernel)
private theorem s523x1_2 : Sum (candidate 523) 193 192 (-15360) := checked (by decide +kernel)
private theorem s523x0_2 : Sum (candidate 523) 1 384 (-9279) := join (a:=1) (n:=192) (m:=192) (z:=6081) (w:=(-15360)) s523x0_1 s523x1_2
private theorem s523x2_3 : Sum (candidate 523) 385 192 9180 := checked (by decide +kernel)
private theorem s523x3_4 : Sum (candidate 523) 577 192 6795 := checked (by decide +kernel)
private theorem s523x4_5 : Sum (candidate 523) 769 192 (-26293) := checked (by decide +kernel)
private theorem s523x3_5 : Sum (candidate 523) 577 384 (-19498) := join (a:=577) (n:=192) (m:=192) (z:=6795) (w:=(-26293)) s523x3_4 s523x4_5
private theorem s523x2_5 : Sum (candidate 523) 385 576 (-10318) := join (a:=385) (n:=192) (m:=384) (z:=9180) (w:=(-19498)) s523x2_3 s523x3_5
private theorem s523x0_5 : Sum (candidate 523) 1 960 (-19597) := join (a:=1) (n:=384) (m:=576) (z:=(-9279)) (w:=(-10318)) s523x0_2 s523x2_5
private theorem s523x5_6 : Sum (candidate 523) 961 192 29440 := checked (by decide +kernel)
private theorem s523x6_7 : Sum (candidate 523) 1153 192 (-7744) := checked (by decide +kernel)
private theorem s523x5_7 : Sum (candidate 523) 961 384 21696 := join (a:=961) (n:=192) (m:=192) (z:=29440) (w:=(-7744)) s523x5_6 s523x6_7
private theorem s523x7_8 : Sum (candidate 523) 1345 192 (-18074) := checked (by decide +kernel)
private theorem s523x8_9 : Sum (candidate 523) 1537 192 (-4334) := checked (by decide +kernel)
private theorem s523x9_10 : Sum (candidate 523) 1729 185 42587 := checked (by decide +kernel)
private theorem s523x8_10 : Sum (candidate 523) 1537 377 38253 := join (a:=1537) (n:=192) (m:=185) (z:=(-4334)) (w:=42587) s523x8_9 s523x9_10
private theorem s523x7_10 : Sum (candidate 523) 1345 569 20179 := join (a:=1345) (n:=192) (m:=377) (z:=(-18074)) (w:=38253) s523x7_8 s523x8_10
private theorem s523x5_10 : Sum (candidate 523) 961 953 41875 := join (a:=961) (n:=384) (m:=569) (z:=21696) (w:=20179) s523x5_7 s523x7_10
private theorem s523x0_10 : Sum (candidate 523) 1 1913 22278 := join (a:=1) (n:=960) (m:=953) (z:=(-19597)) (w:=41875) s523x0_5 s523x5_10
private theorem p523x0_1 : Sum (page 523) 0 32 1761432 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p523x1_2 : Sum (page 523) 32 32 (-1419328) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p523x2_3 : Sum (page 523) 64 32 (-1813785) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p523x1_3 : Sum (page 523) 32 64 (-3233113) := join (a:=32) (n:=32) (m:=32) (z:=(-1419328)) (w:=(-1813785)) p523x1_2 p523x2_3
private theorem p523x0_3 : Sum (page 523) 0 96 (-1471681) := join (a:=0) (n:=32) (m:=64) (z:=1761432) (w:=(-3233113)) p523x0_1 p523x1_3
private theorem p523x3_4 : Sum (page 523) 96 32 1286436 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p523x4_5 : Sum (page 523) 128 32 191188 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p523x3_5 : Sum (page 523) 96 64 1477624 := join (a:=96) (n:=32) (m:=32) (z:=1286436) (w:=191188) p523x3_4 p523x4_5
private theorem p523x5_6 : Sum (page 523) 160 32 61941 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p523x6_7 : Sum (page 523) 192 32 (-837957) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p523x5_7 : Sum (page 523) 160 64 (-776016) := join (a:=160) (n:=32) (m:=32) (z:=61941) (w:=(-837957)) p523x5_6 p523x6_7
private theorem p523x3_7 : Sum (page 523) 96 128 701608 := join (a:=96) (n:=64) (m:=64) (z:=1477624) (w:=(-776016)) p523x3_5 p523x5_7
private theorem p523x0_7 : Sum (page 523) 0 224 (-770073) := join (a:=0) (n:=96) (m:=128) (z:=(-1471681)) (w:=701608) p523x0_3 p523x3_7
private theorem p523x7_8 : Sum (page 523) 224 32 924888 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p523x8_9 : Sum (page 523) 256 32 750600 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p523x7_9 : Sum (page 523) 224 64 1675488 := join (a:=224) (n:=32) (m:=32) (z:=924888) (w:=750600) p523x7_8 p523x8_9
private theorem p523x9_10 : Sum (page 523) 288 32 (-1332554) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p523x10_11 : Sum (page 523) 320 32 (-429888) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p523x9_11 : Sum (page 523) 288 64 (-1762442) := join (a:=288) (n:=32) (m:=32) (z:=(-1332554)) (w:=(-429888)) p523x9_10 p523x10_11
private theorem p523x7_11 : Sum (page 523) 224 128 (-86954) := join (a:=224) (n:=64) (m:=64) (z:=1675488) (w:=(-1762442)) p523x7_9 p523x9_11
private theorem p523x11_12 : Sum (page 523) 352 32 800850 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p523x12_13 : Sum (page 523) 384 32 612274 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p523x11_13 : Sum (page 523) 352 64 1413124 := join (a:=352) (n:=32) (m:=32) (z:=800850) (w:=612274) p523x11_12 p523x12_13
private theorem p523x13_14 : Sum (page 523) 416 32 (-19071) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p523x14_15 : Sum (page 523) 448 32 (-425791) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p523x13_15 : Sum (page 523) 416 64 (-444862) := join (a:=416) (n:=32) (m:=32) (z:=(-19071)) (w:=(-425791)) p523x13_14 p523x14_15
private theorem p523x11_15 : Sum (page 523) 352 128 968262 := join (a:=352) (n:=64) (m:=64) (z:=1413124) (w:=(-444862)) p523x11_13 p523x13_15
private theorem p523x7_15 : Sum (page 523) 224 256 881308 := join (a:=224) (n:=128) (m:=128) (z:=(-86954)) (w:=968262) p523x7_11 p523x11_15
private theorem p523x0_15 : Sum (page 523) 0 480 111235 := join (a:=0) (n:=224) (m:=256) (z:=(-770073)) (w:=881308) p523x0_7 p523x7_15
private theorem p523x15_16 : Sum (page 523) 480 32 (-542413) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p523x16_17 : Sum (page 523) 512 32 463586 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p523x15_17 : Sum (page 523) 480 64 (-78827) := join (a:=480) (n:=32) (m:=32) (z:=(-542413)) (w:=463586) p523x15_16 p523x16_17
private theorem p523x17_18 : Sum (page 523) 544 32 (-555907) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p523x18_19 : Sum (page 523) 576 32 (-10943) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p523x17_19 : Sum (page 523) 544 64 (-566850) := join (a:=544) (n:=32) (m:=32) (z:=(-555907)) (w:=(-10943)) p523x17_18 p523x18_19
private theorem p523x15_19 : Sum (page 523) 480 128 (-645677) := join (a:=480) (n:=64) (m:=64) (z:=(-78827)) (w:=(-566850)) p523x15_17 p523x17_19
private theorem p523x19_20 : Sum (page 523) 608 32 929069 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p523x20_21 : Sum (page 523) 640 32 81119 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p523x19_21 : Sum (page 523) 608 64 1010188 := join (a:=608) (n:=32) (m:=32) (z:=929069) (w:=81119) p523x19_20 p523x20_21
private theorem p523x21_22 : Sum (page 523) 672 32 (-115791) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p523x22_23 : Sum (page 523) 704 32 (-62563) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p523x21_23 : Sum (page 523) 672 64 (-178354) := join (a:=672) (n:=32) (m:=32) (z:=(-115791)) (w:=(-62563)) p523x21_22 p523x22_23
private theorem p523x19_23 : Sum (page 523) 608 128 831834 := join (a:=608) (n:=64) (m:=64) (z:=1010188) (w:=(-178354)) p523x19_21 p523x21_23
private theorem p523x15_23 : Sum (page 523) 480 256 186157 := join (a:=480) (n:=128) (m:=128) (z:=(-645677)) (w:=831834) p523x15_19 p523x19_23
private theorem p523x23_24 : Sum (page 523) 736 32 (-190811) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p523x24_25 : Sum (page 523) 768 32 (-270786) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p523x23_25 : Sum (page 523) 736 64 (-461597) := join (a:=736) (n:=32) (m:=32) (z:=(-190811)) (w:=(-270786)) p523x23_24 p523x24_25
private theorem p523x25_26 : Sum (page 523) 800 32 (-194321) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p523x26_27 : Sum (page 523) 832 32 106845 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p523x25_27 : Sum (page 523) 800 64 (-87476) := join (a:=800) (n:=32) (m:=32) (z:=(-194321)) (w:=106845) p523x25_26 p523x26_27
private theorem p523x23_27 : Sum (page 523) 736 128 (-549073) := join (a:=736) (n:=64) (m:=64) (z:=(-461597)) (w:=(-87476)) p523x23_25 p523x25_27
private theorem p523x27_28 : Sum (page 523) 864 32 (-162329) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p523x28_29 : Sum (page 523) 896 32 120949 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p523x27_29 : Sum (page 523) 864 64 (-41380) := join (a:=864) (n:=32) (m:=32) (z:=(-162329)) (w:=120949) p523x27_28 p523x28_29
private theorem p523x29_30 : Sum (page 523) 928 32 559314 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p523x30_31 : Sum (page 523) 960 16 147634 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p523x29_31 : Sum (page 523) 928 48 706948 := join (a:=928) (n:=32) (m:=16) (z:=559314) (w:=147634) p523x29_30 p523x30_31
private theorem p523x27_31 : Sum (page 523) 864 112 665568 := join (a:=864) (n:=64) (m:=48) (z:=(-41380)) (w:=706948) p523x27_29 p523x29_31
private theorem p523x23_31 : Sum (page 523) 736 240 116495 := join (a:=736) (n:=128) (m:=112) (z:=(-549073)) (w:=665568) p523x23_27 p523x27_31
private theorem p523x15_31 : Sum (page 523) 480 496 302652 := join (a:=480) (n:=256) (m:=240) (z:=186157) (w:=116495) p523x15_23 p523x23_31
private theorem p523x0_31 : Sum (page 523) 0 976 413887 := join (a:=0) (n:=480) (m:=496) (z:=111235) (w:=302652) p523x0_15 p523x15_31
private theorem r523 : Mixed 523 524 := rect_one (certify (K:=1913) (blocks:=976) (s:=22278) (t:=413887) (by decide +kernel) s523x0_10 p523x0_31 (by decide +kernel))
private theorem g523 : Mixed 524 529 := from_sparse (skip_interval (n:=5) (w:=0x10088080604) (by decide +kernel))
private theorem s529x0_1 : Sum (candidate 529) 1 192 6964 := checked (by decide +kernel)
private theorem s529x1_2 : Sum (candidate 529) 193 192 (-19110) := checked (by decide +kernel)
private theorem s529x0_2 : Sum (candidate 529) 1 384 (-12146) := join (a:=1) (n:=192) (m:=192) (z:=6964) (w:=(-19110)) s529x0_1 s529x1_2
private theorem s529x2_3 : Sum (candidate 529) 385 192 7956 := checked (by decide +kernel)
private theorem s529x3_4 : Sum (candidate 529) 577 192 12738 := checked (by decide +kernel)
private theorem s529x4_5 : Sum (candidate 529) 769 192 (-30847) := checked (by decide +kernel)
private theorem s529x3_5 : Sum (candidate 529) 577 384 (-18109) := join (a:=577) (n:=192) (m:=192) (z:=12738) (w:=(-30847)) s529x3_4 s529x4_5
private theorem s529x2_5 : Sum (candidate 529) 385 576 (-10153) := join (a:=385) (n:=192) (m:=384) (z:=7956) (w:=(-18109)) s529x2_3 s529x3_5
private theorem s529x0_5 : Sum (candidate 529) 1 960 (-22299) := join (a:=1) (n:=384) (m:=576) (z:=(-12146)) (w:=(-10153)) s529x0_2 s529x2_5
private theorem s529x5_6 : Sum (candidate 529) 961 192 34055 := checked (by decide +kernel)
private theorem s529x6_7 : Sum (candidate 529) 1153 192 (-11137) := checked (by decide +kernel)
private theorem s529x5_7 : Sum (candidate 529) 961 384 22918 := join (a:=961) (n:=192) (m:=192) (z:=34055) (w:=(-11137)) s529x5_6 s529x6_7
private theorem s529x7_8 : Sum (candidate 529) 1345 192 (-16066) := checked (by decide +kernel)
private theorem s529x8_9 : Sum (candidate 529) 1537 192 (-1109) := checked (by decide +kernel)
private theorem s529x9_10 : Sum (candidate 529) 1729 163 38502 := checked (by decide +kernel)
private theorem s529x8_10 : Sum (candidate 529) 1537 355 37393 := join (a:=1537) (n:=192) (m:=163) (z:=(-1109)) (w:=38502) s529x8_9 s529x9_10
private theorem s529x7_10 : Sum (candidate 529) 1345 547 21327 := join (a:=1345) (n:=192) (m:=355) (z:=(-16066)) (w:=37393) s529x7_8 s529x8_10
private theorem s529x5_10 : Sum (candidate 529) 961 931 44245 := join (a:=961) (n:=384) (m:=547) (z:=22918) (w:=21327) s529x5_7 s529x7_10
private theorem s529x0_10 : Sum (candidate 529) 1 1891 21946 := join (a:=1) (n:=960) (m:=931) (z:=(-22299)) (w:=44245) s529x0_5 s529x5_10
private theorem p529x0_1 : Sum (page 529) 0 32 1741468 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p529x1_2 : Sum (page 529) 32 32 (-1403307) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p529x2_3 : Sum (page 529) 64 32 (-1793158) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p529x1_3 : Sum (page 529) 32 64 (-3196465) := join (a:=32) (n:=32) (m:=32) (z:=(-1403307)) (w:=(-1793158)) p529x1_2 p529x2_3
private theorem p529x0_3 : Sum (page 529) 0 96 (-1454997) := join (a:=0) (n:=32) (m:=64) (z:=1741468) (w:=(-3196465)) p529x0_1 p529x1_3
private theorem p529x3_4 : Sum (page 529) 96 32 1271813 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p529x4_5 : Sum (page 529) 128 32 188928 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p529x3_5 : Sum (page 529) 96 64 1460741 := join (a:=96) (n:=32) (m:=32) (z:=1271813) (w:=188928) p529x3_4 p529x4_5
private theorem p529x5_6 : Sum (page 529) 160 32 61225 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p529x6_7 : Sum (page 529) 192 32 (-828410) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p529x5_7 : Sum (page 529) 160 64 (-767185) := join (a:=160) (n:=32) (m:=32) (z:=61225) (w:=(-828410)) p529x5_6 p529x6_7
private theorem p529x3_7 : Sum (page 529) 96 128 693556 := join (a:=96) (n:=64) (m:=64) (z:=1460741) (w:=(-767185)) p529x3_5 p529x5_7
private theorem p529x0_7 : Sum (page 529) 0 224 (-761441) := join (a:=0) (n:=96) (m:=128) (z:=(-1454997)) (w:=693556) p529x0_3 p529x3_7
private theorem p529x7_8 : Sum (page 529) 224 32 914407 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p529x8_9 : Sum (page 529) 256 32 742056 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p529x7_9 : Sum (page 529) 224 64 1656463 := join (a:=224) (n:=32) (m:=32) (z:=914407) (w:=742056) p529x7_8 p529x8_9
private theorem p529x9_10 : Sum (page 529) 288 32 (-1317420) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p529x10_11 : Sum (page 529) 320 32 (-424979) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p529x9_11 : Sum (page 529) 288 64 (-1742399) := join (a:=288) (n:=32) (m:=32) (z:=(-1317420)) (w:=(-424979)) p529x9_10 p529x10_11
private theorem p529x7_11 : Sum (page 529) 224 128 (-85936) := join (a:=224) (n:=64) (m:=64) (z:=1656463) (w:=(-1742399)) p529x7_9 p529x9_11
private theorem p529x11_12 : Sum (page 529) 352 32 791716 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p529x12_13 : Sum (page 529) 384 32 605330 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p529x11_13 : Sum (page 529) 352 64 1397046 := join (a:=352) (n:=32) (m:=32) (z:=791716) (w:=605330) p529x11_12 p529x12_13
private theorem p529x13_14 : Sum (page 529) 416 32 (-18805) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p529x14_15 : Sum (page 529) 448 32 (-421018) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p529x13_15 : Sum (page 529) 416 64 (-439823) := join (a:=416) (n:=32) (m:=32) (z:=(-18805)) (w:=(-421018)) p529x13_14 p529x14_15
private theorem p529x11_15 : Sum (page 529) 352 128 957223 := join (a:=352) (n:=64) (m:=64) (z:=1397046) (w:=(-439823)) p529x11_13 p529x13_15
private theorem p529x7_15 : Sum (page 529) 224 256 871287 := join (a:=224) (n:=128) (m:=128) (z:=(-85936)) (w:=957223) p529x7_11 p529x11_15
private theorem p529x0_15 : Sum (page 529) 0 480 109846 := join (a:=0) (n:=224) (m:=256) (z:=(-761441)) (w:=871287) p529x0_7 p529x7_15
private theorem p529x15_16 : Sum (page 529) 480 32 (-536244) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p529x16_17 : Sum (page 529) 512 32 458356 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p529x15_17 : Sum (page 529) 480 64 (-77888) := join (a:=480) (n:=32) (m:=32) (z:=(-536244)) (w:=458356) p529x15_16 p529x16_17
private theorem p529x17_18 : Sum (page 529) 544 32 (-549596) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p529x18_19 : Sum (page 529) 576 32 (-10795) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p529x17_19 : Sum (page 529) 544 64 (-560391) := join (a:=544) (n:=32) (m:=32) (z:=(-549596)) (w:=(-10795)) p529x17_18 p529x18_19
private theorem p529x15_19 : Sum (page 529) 480 128 (-638279) := join (a:=480) (n:=64) (m:=64) (z:=(-77888)) (w:=(-560391)) p529x15_17 p529x17_19
private theorem p529x19_20 : Sum (page 529) 608 32 918494 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p529x20_21 : Sum (page 529) 640 32 80348 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p529x19_21 : Sum (page 529) 608 64 998842 := join (a:=608) (n:=32) (m:=32) (z:=918494) (w:=80348) p529x19_20 p529x20_21
private theorem p529x21_22 : Sum (page 529) 672 32 (-114615) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p529x22_23 : Sum (page 529) 704 32 (-61846) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p529x21_23 : Sum (page 529) 672 64 (-176461) := join (a:=672) (n:=32) (m:=32) (z:=(-114615)) (w:=(-61846)) p529x21_22 p529x22_23
private theorem p529x19_23 : Sum (page 529) 608 128 822381 := join (a:=608) (n:=64) (m:=64) (z:=998842) (w:=(-176461)) p529x19_21 p529x21_23
private theorem p529x15_23 : Sum (page 529) 480 256 184102 := join (a:=480) (n:=128) (m:=128) (z:=(-638279)) (w:=822381) p529x15_19 p529x19_23
private theorem p529x23_24 : Sum (page 529) 736 32 (-188580) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p529x24_25 : Sum (page 529) 768 32 (-267729) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p529x23_25 : Sum (page 529) 736 64 (-456309) := join (a:=736) (n:=32) (m:=32) (z:=(-188580)) (w:=(-267729)) p529x23_24 p529x24_25
private theorem p529x25_26 : Sum (page 529) 800 32 (-192235) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p529x26_27 : Sum (page 529) 832 32 105655 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p529x25_27 : Sum (page 529) 800 64 (-86580) := join (a:=800) (n:=32) (m:=32) (z:=(-192235)) (w:=105655) p529x25_26 p529x26_27
private theorem p529x23_27 : Sum (page 529) 736 128 (-542889) := join (a:=736) (n:=64) (m:=64) (z:=(-456309)) (w:=(-86580)) p529x23_25 p529x25_27
private theorem p529x27_28 : Sum (page 529) 864 32 (-160484) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p529x28_29 : Sum (page 529) 896 32 119671 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p529x27_29 : Sum (page 529) 864 64 (-40813) := join (a:=864) (n:=32) (m:=32) (z:=(-160484)) (w:=119671) p529x27_28 p529x28_29
private theorem p529x29_30 : Sum (page 529) 928 32 553002 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p529x30_31 : Sum (page 529) 960 16 145955 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p529x29_31 : Sum (page 529) 928 48 698957 := join (a:=928) (n:=32) (m:=16) (z:=553002) (w:=145955) p529x29_30 p529x30_31
private theorem p529x27_31 : Sum (page 529) 864 112 658144 := join (a:=864) (n:=64) (m:=48) (z:=(-40813)) (w:=698957) p529x27_29 p529x29_31
private theorem p529x23_31 : Sum (page 529) 736 240 115255 := join (a:=736) (n:=128) (m:=112) (z:=(-542889)) (w:=658144) p529x23_27 p529x27_31
private theorem p529x15_31 : Sum (page 529) 480 496 299357 := join (a:=480) (n:=256) (m:=240) (z:=184102) (w:=115255) p529x15_23 p529x23_31
private theorem p529x0_31 : Sum (page 529) 0 976 409203 := join (a:=0) (n:=480) (m:=496) (z:=109846) (w:=299357) p529x0_15 p529x15_31
private theorem r529 : Mixed 529 530 := rect_one (certify (K:=1891) (blocks:=976) (s:=21946) (t:=409203) (by decide +kernel) s529x0_10 p529x0_31 (by decide +kernel))
private theorem g529 : Mixed 530 541 := from_sparse (skip_interval (n:=11) (w:=0x101602018200a02068101202) (by decide +kernel))
private theorem s541x0_1 : Sum (candidate 541) 1 192 8525 := checked (by decide +kernel)
private theorem s541x1_2 : Sum (candidate 541) 193 192 (-22620) := checked (by decide +kernel)
private theorem s541x0_2 : Sum (candidate 541) 1 384 (-14095) := join (a:=1) (n:=192) (m:=192) (z:=8525) (w:=(-22620)) s541x0_1 s541x1_2
private theorem s541x2_3 : Sum (candidate 541) 385 192 2222 := checked (by decide +kernel)
private theorem s541x3_4 : Sum (candidate 541) 577 192 25979 := checked (by decide +kernel)
private theorem s541x4_5 : Sum (candidate 541) 769 192 (-40767) := checked (by decide +kernel)
private theorem s541x3_5 : Sum (candidate 541) 577 384 (-14788) := join (a:=577) (n:=192) (m:=192) (z:=25979) (w:=(-40767)) s541x3_4 s541x4_5
private theorem s541x2_5 : Sum (candidate 541) 385 576 (-12566) := join (a:=385) (n:=192) (m:=384) (z:=2222) (w:=(-14788)) s541x2_3 s541x3_5
private theorem s541x0_5 : Sum (candidate 541) 1 960 (-26661) := join (a:=1) (n:=384) (m:=576) (z:=(-14095)) (w:=(-12566)) s541x0_2 s541x2_5
private theorem s541x5_6 : Sum (candidate 541) 961 192 42183 := checked (by decide +kernel)
private theorem s541x6_7 : Sum (candidate 541) 1153 192 (-18356) := checked (by decide +kernel)
private theorem s541x5_7 : Sum (candidate 541) 961 384 23827 := join (a:=961) (n:=192) (m:=192) (z:=42183) (w:=(-18356)) s541x5_6 s541x6_7
private theorem s541x7_8 : Sum (candidate 541) 1345 192 (-14258) := checked (by decide +kernel)
private theorem s541x8_9 : Sum (candidate 541) 1537 192 12519 := checked (by decide +kernel)
private theorem s541x9_10 : Sum (candidate 541) 1729 121 26192 := checked (by decide +kernel)
private theorem s541x8_10 : Sum (candidate 541) 1537 313 38711 := join (a:=1537) (n:=192) (m:=121) (z:=12519) (w:=26192) s541x8_9 s541x9_10
private theorem s541x7_10 : Sum (candidate 541) 1345 505 24453 := join (a:=1345) (n:=192) (m:=313) (z:=(-14258)) (w:=38711) s541x7_8 s541x8_10
private theorem s541x5_10 : Sum (candidate 541) 961 889 48280 := join (a:=961) (n:=384) (m:=505) (z:=23827) (w:=24453) s541x5_7 s541x7_10
private theorem s541x0_10 : Sum (candidate 541) 1 1849 21619 := join (a:=1) (n:=960) (m:=889) (z:=(-26661)) (w:=48280) s541x0_5 s541x5_10
private theorem p541x0_1 : Sum (page 541) 0 32 1702756 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p541x1_2 : Sum (page 541) 32 32 (-1372166) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p541x2_3 : Sum (page 541) 64 32 (-1753403) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p541x1_3 : Sum (page 541) 32 64 (-3125569) := join (a:=32) (n:=32) (m:=32) (z:=(-1372166)) (w:=(-1753403)) p541x1_2 p541x2_3
private theorem p541x0_3 : Sum (page 541) 0 96 (-1422813) := join (a:=0) (n:=32) (m:=64) (z:=1702756) (w:=(-3125569)) p541x0_1 p541x1_3
private theorem p541x3_4 : Sum (page 541) 96 32 1243681 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p541x4_5 : Sum (page 541) 128 32 184797 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p541x3_5 : Sum (page 541) 96 64 1428478 := join (a:=96) (n:=32) (m:=32) (z:=1243681) (w:=184797) p541x3_4 p541x4_5
private theorem p541x5_6 : Sum (page 541) 160 32 59884 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p541x6_7 : Sum (page 541) 192 32 (-810017) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p541x5_7 : Sum (page 541) 160 64 (-750133) := join (a:=160) (n:=32) (m:=32) (z:=59884) (w:=(-810017)) p541x5_6 p541x6_7
private theorem p541x3_7 : Sum (page 541) 96 128 678345 := join (a:=96) (n:=64) (m:=64) (z:=1428478) (w:=(-750133)) p541x3_5 p541x5_7
private theorem p541x0_7 : Sum (page 541) 0 224 (-744468) := join (a:=0) (n:=96) (m:=128) (z:=(-1422813)) (w:=678345) p541x0_3 p541x3_7
private theorem p541x7_8 : Sum (page 541) 224 32 894132 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p541x8_9 : Sum (page 541) 256 32 725618 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p541x7_9 : Sum (page 541) 224 64 1619750 := join (a:=224) (n:=32) (m:=32) (z:=894132) (w:=725618) p541x7_8 p541x8_9
private theorem p541x9_10 : Sum (page 541) 288 32 (-1288246) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p541x10_11 : Sum (page 541) 320 32 (-415596) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p541x9_11 : Sum (page 541) 288 64 (-1703842) := join (a:=288) (n:=32) (m:=32) (z:=(-1288246)) (w:=(-415596)) p541x9_10 p541x10_11
private theorem p541x7_11 : Sum (page 541) 224 128 (-84092) := join (a:=224) (n:=64) (m:=64) (z:=1619750) (w:=(-1703842)) p541x7_9 p541x9_11
private theorem p541x11_12 : Sum (page 541) 352 32 774249 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p541x12_13 : Sum (page 541) 384 32 591844 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p541x11_13 : Sum (page 541) 352 64 1366093 := join (a:=352) (n:=32) (m:=32) (z:=774249) (w:=591844) p541x11_12 p541x12_13
private theorem p541x13_14 : Sum (page 541) 416 32 (-18417) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p541x14_15 : Sum (page 541) 448 32 (-411614) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p541x13_15 : Sum (page 541) 416 64 (-430031) := join (a:=416) (n:=32) (m:=32) (z:=(-18417)) (w:=(-411614)) p541x13_14 p541x14_15
private theorem p541x11_15 : Sum (page 541) 352 128 936062 := join (a:=352) (n:=64) (m:=64) (z:=1366093) (w:=(-430031)) p541x11_13 p541x13_15
private theorem p541x7_15 : Sum (page 541) 224 256 851970 := join (a:=224) (n:=128) (m:=128) (z:=(-84092)) (w:=936062) p541x7_11 p541x11_15
private theorem p541x0_15 : Sum (page 541) 0 480 107502 := join (a:=0) (n:=224) (m:=256) (z:=(-744468)) (w:=851970) p541x0_7 p541x7_15
private theorem p541x15_16 : Sum (page 541) 480 32 (-524315) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p541x16_17 : Sum (page 541) 512 32 448176 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p541x15_17 : Sum (page 541) 480 64 (-76139) := join (a:=480) (n:=32) (m:=32) (z:=(-524315)) (w:=448176) p541x15_16 p541x16_17
private theorem p541x17_18 : Sum (page 541) 544 32 (-537495) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p541x18_19 : Sum (page 541) 576 32 (-10670) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p541x17_19 : Sum (page 541) 544 64 (-548165) := join (a:=544) (n:=32) (m:=32) (z:=(-537495)) (w:=(-10670)) p541x17_18 p541x18_19
private theorem p541x15_19 : Sum (page 541) 480 128 (-624304) := join (a:=480) (n:=64) (m:=64) (z:=(-76139)) (w:=(-548165)) p541x15_17 p541x17_19
private theorem p541x19_20 : Sum (page 541) 608 32 898110 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p541x20_21 : Sum (page 541) 640 32 78396 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p541x19_21 : Sum (page 541) 608 64 976506 := join (a:=608) (n:=32) (m:=32) (z:=898110) (w:=78396) p541x19_20 p541x20_21
private theorem p541x21_22 : Sum (page 541) 672 32 (-112013) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p541x22_23 : Sum (page 541) 704 32 (-60396) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p541x21_23 : Sum (page 541) 672 64 (-172409) := join (a:=672) (n:=32) (m:=32) (z:=(-112013)) (w:=(-60396)) p541x21_22 p541x22_23
private theorem p541x19_23 : Sum (page 541) 608 128 804097 := join (a:=608) (n:=64) (m:=64) (z:=976506) (w:=(-172409)) p541x19_21 p541x21_23
private theorem p541x15_23 : Sum (page 541) 480 256 179793 := join (a:=480) (n:=128) (m:=128) (z:=(-624304)) (w:=804097) p541x15_19 p541x19_23
private theorem p541x23_24 : Sum (page 541) 736 32 (-184511) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p541x24_25 : Sum (page 541) 768 32 (-261812) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p541x23_25 : Sum (page 541) 736 64 (-446323) := join (a:=736) (n:=32) (m:=32) (z:=(-184511)) (w:=(-261812)) p541x23_24 p541x24_25
private theorem p541x25_26 : Sum (page 541) 800 32 (-187888) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p541x26_27 : Sum (page 541) 832 32 103307 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p541x25_27 : Sum (page 541) 800 64 (-84581) := join (a:=800) (n:=32) (m:=32) (z:=(-187888)) (w:=103307) p541x25_26 p541x26_27
private theorem p541x23_27 : Sum (page 541) 736 128 (-530904) := join (a:=736) (n:=64) (m:=64) (z:=(-446323)) (w:=(-84581)) p541x23_25 p541x25_27
private theorem p541x27_28 : Sum (page 541) 864 32 (-156930) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p541x28_29 : Sum (page 541) 896 32 116991 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p541x27_29 : Sum (page 541) 864 64 (-39939) := join (a:=864) (n:=32) (m:=32) (z:=(-156930)) (w:=116991) p541x27_28 p541x28_29
private theorem p541x29_30 : Sum (page 541) 928 32 540770 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p541x30_31 : Sum (page 541) 960 16 142732 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p541x29_31 : Sum (page 541) 928 48 683502 := join (a:=928) (n:=32) (m:=16) (z:=540770) (w:=142732) p541x29_30 p541x30_31
private theorem p541x27_31 : Sum (page 541) 864 112 643563 := join (a:=864) (n:=64) (m:=48) (z:=(-39939)) (w:=683502) p541x27_29 p541x29_31
private theorem p541x23_31 : Sum (page 541) 736 240 112659 := join (a:=736) (n:=128) (m:=112) (z:=(-530904)) (w:=643563) p541x23_27 p541x27_31
private theorem p541x15_31 : Sum (page 541) 480 496 292452 := join (a:=480) (n:=256) (m:=240) (z:=179793) (w:=112659) p541x15_23 p541x23_31
private theorem p541x0_31 : Sum (page 541) 0 976 399954 := join (a:=0) (n:=480) (m:=496) (z:=107502) (w:=292452) p541x0_15 p541x15_31
private theorem r541 : Mixed 541 542 := rect_one (certify (K:=1849) (blocks:=976) (s:=21619) (t:=399954) (by decide +kernel) s541x0_10 p541x0_31 (by decide +kernel))
private theorem g541 : Mixed 542 547 := from_sparse (skip_interval (n:=5) (w:=0x2028440602) (by decide +kernel))
private theorem s547x0_1 : Sum (candidate 547) 1 192 7789 := checked (by decide +kernel)
private theorem s547x1_2 : Sum (candidate 547) 193 192 (-21750) := checked (by decide +kernel)
private theorem s547x0_2 : Sum (candidate 547) 1 384 (-13961) := join (a:=1) (n:=192) (m:=192) (z:=7789) (w:=(-21750)) s547x0_1 s547x1_2
private theorem s547x2_3 : Sum (candidate 547) 385 192 92 := checked (by decide +kernel)
private theorem s547x3_4 : Sum (candidate 547) 577 192 30554 := checked (by decide +kernel)
private theorem s547x4_5 : Sum (candidate 547) 769 192 (-43424) := checked (by decide +kernel)
private theorem s547x3_5 : Sum (candidate 547) 577 384 (-12870) := join (a:=577) (n:=192) (m:=192) (z:=30554) (w:=(-43424)) s547x3_4 s547x4_5
private theorem s547x2_5 : Sum (candidate 547) 385 576 (-12778) := join (a:=385) (n:=192) (m:=384) (z:=92) (w:=(-12870)) s547x2_3 s547x3_5
private theorem s547x0_5 : Sum (candidate 547) 1 960 (-26739) := join (a:=1) (n:=384) (m:=576) (z:=(-13961)) (w:=(-12778)) s547x0_2 s547x2_5
private theorem s547x5_6 : Sum (candidate 547) 961 192 44101 := checked (by decide +kernel)
private theorem s547x6_7 : Sum (candidate 547) 1153 192 (-20214) := checked (by decide +kernel)
private theorem s547x5_7 : Sum (candidate 547) 961 384 23887 := join (a:=961) (n:=192) (m:=192) (z:=44101) (w:=(-20214)) s547x5_6 s547x6_7
private theorem s547x7_8 : Sum (candidate 547) 1345 192 (-16726) := checked (by decide +kernel)
private theorem s547x8_9 : Sum (candidate 547) 1537 192 22154 := checked (by decide +kernel)
private theorem s547x9_10 : Sum (candidate 547) 1729 101 18688 := checked (by decide +kernel)
private theorem s547x8_10 : Sum (candidate 547) 1537 293 40842 := join (a:=1537) (n:=192) (m:=101) (z:=22154) (w:=18688) s547x8_9 s547x9_10
private theorem s547x7_10 : Sum (candidate 547) 1345 485 24116 := join (a:=1345) (n:=192) (m:=293) (z:=(-16726)) (w:=40842) s547x7_8 s547x8_10
private theorem s547x5_10 : Sum (candidate 547) 961 869 48003 := join (a:=961) (n:=384) (m:=485) (z:=23887) (w:=24116) s547x5_7 s547x7_10
private theorem s547x0_10 : Sum (candidate 547) 1 1829 21264 := join (a:=1) (n:=960) (m:=869) (z:=(-26739)) (w:=48003) s547x0_5 s547x5_10
private theorem p547x0_1 : Sum (page 547) 0 32 1684164 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p547x1_2 : Sum (page 547) 32 32 (-1357098) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p547x2_3 : Sum (page 547) 64 32 (-1734218) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p547x1_3 : Sum (page 547) 32 64 (-3091316) := join (a:=32) (n:=32) (m:=32) (z:=(-1357098)) (w:=(-1734218)) p547x1_2 p547x2_3
private theorem p547x0_3 : Sum (page 547) 0 96 (-1407152) := join (a:=0) (n:=32) (m:=64) (z:=1684164) (w:=(-3091316)) p547x0_1 p547x1_3
private theorem p547x3_4 : Sum (page 547) 96 32 1229954 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p547x4_5 : Sum (page 547) 128 32 182733 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p547x3_5 : Sum (page 547) 96 64 1412687 := join (a:=96) (n:=32) (m:=32) (z:=1229954) (w:=182733) p547x3_4 p547x4_5
private theorem p547x5_6 : Sum (page 547) 160 32 59234 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p547x6_7 : Sum (page 547) 192 32 (-801164) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p547x5_7 : Sum (page 547) 160 64 (-741930) := join (a:=160) (n:=32) (m:=32) (z:=59234) (w:=(-801164)) p547x5_6 p547x6_7
private theorem p547x3_7 : Sum (page 547) 96 128 670757 := join (a:=96) (n:=64) (m:=64) (z:=1412687) (w:=(-741930)) p547x3_5 p547x5_7
private theorem p547x0_7 : Sum (page 547) 0 224 (-736395) := join (a:=0) (n:=96) (m:=128) (z:=(-1407152)) (w:=670757) p547x0_3 p547x3_7
private theorem p547x7_8 : Sum (page 547) 224 32 884339 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p547x8_9 : Sum (page 547) 256 32 717638 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p547x7_9 : Sum (page 547) 224 64 1601977 := join (a:=224) (n:=32) (m:=32) (z:=884339) (w:=717638) p547x7_8 p547x8_9
private theorem p547x9_10 : Sum (page 547) 288 32 (-1274039) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p547x10_11 : Sum (page 547) 320 32 (-410984) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p547x9_11 : Sum (page 547) 288 64 (-1685023) := join (a:=288) (n:=32) (m:=32) (z:=(-1274039)) (w:=(-410984)) p547x9_10 p547x10_11
private theorem p547x7_11 : Sum (page 547) 224 128 (-83046) := join (a:=224) (n:=64) (m:=64) (z:=1601977) (w:=(-1685023)) p547x7_9 p547x9_11
private theorem p547x11_12 : Sum (page 547) 352 32 765692 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p547x12_13 : Sum (page 547) 384 32 585428 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p547x11_13 : Sum (page 547) 352 64 1351120 := join (a:=352) (n:=32) (m:=32) (z:=765692) (w:=585428) p547x11_12 p547x12_13
private theorem p547x13_14 : Sum (page 547) 416 32 (-18213) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p547x14_15 : Sum (page 547) 448 32 (-407109) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p547x13_15 : Sum (page 547) 416 64 (-425322) := join (a:=416) (n:=32) (m:=32) (z:=(-18213)) (w:=(-407109)) p547x13_14 p547x14_15
private theorem p547x11_15 : Sum (page 547) 352 128 925798 := join (a:=352) (n:=64) (m:=64) (z:=1351120) (w:=(-425322)) p547x11_13 p547x13_15
private theorem p547x7_15 : Sum (page 547) 224 256 842752 := join (a:=224) (n:=128) (m:=128) (z:=(-83046)) (w:=925798) p547x7_11 p547x11_15
private theorem p547x0_15 : Sum (page 547) 0 480 106357 := join (a:=0) (n:=224) (m:=256) (z:=(-736395)) (w:=842752) p547x0_7 p547x7_15
private theorem p547x15_16 : Sum (page 547) 480 32 (-518584) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p547x16_17 : Sum (page 547) 512 32 443235 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p547x15_17 : Sum (page 547) 480 64 (-75349) := join (a:=480) (n:=32) (m:=32) (z:=(-518584)) (w:=443235) p547x15_16 p547x16_17
private theorem p547x17_18 : Sum (page 547) 544 32 (-531608) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p547x18_19 : Sum (page 547) 576 32 (-10538) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p547x17_19 : Sum (page 547) 544 64 (-542146) := join (a:=544) (n:=32) (m:=32) (z:=(-531608)) (w:=(-10538)) p547x17_18 p547x18_19
private theorem p547x15_19 : Sum (page 547) 480 128 (-617495) := join (a:=480) (n:=64) (m:=64) (z:=(-75349)) (w:=(-542146)) p547x15_17 p547x17_19
private theorem p547x19_20 : Sum (page 547) 608 32 888231 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p547x20_21 : Sum (page 547) 640 32 77615 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p547x19_21 : Sum (page 547) 608 64 965846 := join (a:=608) (n:=32) (m:=32) (z:=888231) (w:=77615) p547x19_20 p547x20_21
private theorem p547x21_22 : Sum (page 547) 672 32 (-110790) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p547x22_23 : Sum (page 547) 704 32 (-59753) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p547x21_23 : Sum (page 547) 672 64 (-170543) := join (a:=672) (n:=32) (m:=32) (z:=(-110790)) (w:=(-59753)) p547x21_22 p547x22_23
private theorem p547x19_23 : Sum (page 547) 608 128 795303 := join (a:=608) (n:=64) (m:=64) (z:=965846) (w:=(-170543)) p547x19_21 p547x21_23
private theorem p547x15_23 : Sum (page 547) 480 256 177808 := join (a:=480) (n:=128) (m:=128) (z:=(-617495)) (w:=795303) p547x15_19 p547x19_23
private theorem p547x23_24 : Sum (page 547) 736 32 (-182428) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p547x24_25 : Sum (page 547) 768 32 (-258882) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p547x23_25 : Sum (page 547) 736 64 (-441310) := join (a:=736) (n:=32) (m:=32) (z:=(-182428)) (w:=(-258882)) p547x23_24 p547x24_25
private theorem p547x25_26 : Sum (page 547) 800 32 (-185816) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p547x26_27 : Sum (page 547) 832 32 102253 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p547x25_27 : Sum (page 547) 800 64 (-83563) := join (a:=800) (n:=32) (m:=32) (z:=(-185816)) (w:=102253) p547x25_26 p547x26_27
private theorem p547x23_27 : Sum (page 547) 736 128 (-524873) := join (a:=736) (n:=64) (m:=64) (z:=(-441310)) (w:=(-83563)) p547x23_25 p547x25_27
private theorem p547x27_28 : Sum (page 547) 864 32 (-155172) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p547x28_29 : Sum (page 547) 896 32 115753 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p547x27_29 : Sum (page 547) 864 64 (-39419) := join (a:=864) (n:=32) (m:=32) (z:=(-155172)) (w:=115753) p547x27_28 p547x28_29
private theorem p547x29_30 : Sum (page 547) 928 32 534756 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p547x30_31 : Sum (page 547) 960 16 141120 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p547x29_31 : Sum (page 547) 928 48 675876 := join (a:=928) (n:=32) (m:=16) (z:=534756) (w:=141120) p547x29_30 p547x30_31
private theorem p547x27_31 : Sum (page 547) 864 112 636457 := join (a:=864) (n:=64) (m:=48) (z:=(-39419)) (w:=675876) p547x27_29 p547x29_31
private theorem p547x23_31 : Sum (page 547) 736 240 111584 := join (a:=736) (n:=128) (m:=112) (z:=(-524873)) (w:=636457) p547x23_27 p547x27_31
private theorem p547x15_31 : Sum (page 547) 480 496 289392 := join (a:=480) (n:=256) (m:=240) (z:=177808) (w:=111584) p547x15_23 p547x23_31
private theorem p547x0_31 : Sum (page 547) 0 976 395749 := join (a:=0) (n:=480) (m:=496) (z:=106357) (w:=289392) p547x0_15 p547x15_31
private theorem r547 : Mixed 547 548 := rect_one (certify (K:=1829) (blocks:=976) (s:=21264) (t:=395749) (by decide +kernel) s547x0_10 p547x0_31 (by decide +kernel))
private theorem g547 : Mixed 548 557 := from_sparse (skip_interval (n:=9) (w:=0x4018080e08098081204) (by decide +kernel))
private theorem s557x0_1 : Sum (candidate 557) 1 192 6939 := checked (by decide +kernel)
private theorem s557x1_2 : Sum (candidate 557) 193 192 (-21289) := checked (by decide +kernel)
private theorem s557x0_2 : Sum (candidate 557) 1 384 (-14350) := join (a:=1) (n:=192) (m:=192) (z:=6939) (w:=(-21289)) s557x0_1 s557x1_2
private theorem s557x2_3 : Sum (candidate 557) 385 192 378 := checked (by decide +kernel)
private theorem s557x3_4 : Sum (candidate 557) 577 192 32942 := checked (by decide +kernel)
private theorem s557x4_5 : Sum (candidate 557) 769 192 (-43861) := checked (by decide +kernel)
private theorem s557x3_5 : Sum (candidate 557) 577 384 (-10919) := join (a:=577) (n:=192) (m:=192) (z:=32942) (w:=(-43861)) s557x3_4 s557x4_5
private theorem s557x2_5 : Sum (candidate 557) 385 576 (-10541) := join (a:=385) (n:=192) (m:=384) (z:=378) (w:=(-10919)) s557x2_3 s557x3_5
private theorem s557x0_5 : Sum (candidate 557) 1 960 (-24891) := join (a:=1) (n:=384) (m:=576) (z:=(-14350)) (w:=(-10541)) s557x0_2 s557x2_5
private theorem s557x5_6 : Sum (candidate 557) 961 192 42345 := checked (by decide +kernel)
private theorem s557x6_7 : Sum (candidate 557) 1153 192 (-21508) := checked (by decide +kernel)
private theorem s557x5_7 : Sum (candidate 557) 961 384 20837 := join (a:=961) (n:=192) (m:=192) (z:=42345) (w:=(-21508)) s557x5_6 s557x6_7
private theorem s557x7_8 : Sum (candidate 557) 1345 192 (-17321) := checked (by decide +kernel)
private theorem s557x8_9 : Sum (candidate 557) 1537 192 32798 := checked (by decide +kernel)
private theorem s557x9_10 : Sum (candidate 557) 1729 68 9390 := checked (by decide +kernel)
private theorem s557x8_10 : Sum (candidate 557) 1537 260 42188 := join (a:=1537) (n:=192) (m:=68) (z:=32798) (w:=9390) s557x8_9 s557x9_10
private theorem s557x7_10 : Sum (candidate 557) 1345 452 24867 := join (a:=1345) (n:=192) (m:=260) (z:=(-17321)) (w:=42188) s557x7_8 s557x8_10
private theorem s557x5_10 : Sum (candidate 557) 961 836 45704 := join (a:=961) (n:=384) (m:=452) (z:=20837) (w:=24867) s557x5_7 s557x7_10
private theorem s557x0_10 : Sum (candidate 557) 1 1796 20813 := join (a:=1) (n:=960) (m:=836) (z:=(-24891)) (w:=45704) s557x0_5 s557x5_10
private theorem p557x0_1 : Sum (page 557) 0 32 1653886 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p557x1_2 : Sum (page 557) 32 32 (-1332811) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p557x2_3 : Sum (page 557) 64 32 (-1702992) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p557x1_3 : Sum (page 557) 32 64 (-3035803) := join (a:=32) (n:=32) (m:=32) (z:=(-1332811)) (w:=(-1702992)) p557x1_2 p557x2_3
private theorem p557x0_3 : Sum (page 557) 0 96 (-1381917) := join (a:=0) (n:=32) (m:=64) (z:=1653886) (w:=(-3035803)) p557x0_1 p557x1_3
private theorem p557x3_4 : Sum (page 557) 96 32 1207913 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p557x4_5 : Sum (page 557) 128 32 179489 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p557x3_5 : Sum (page 557) 96 64 1387402 := join (a:=96) (n:=32) (m:=32) (z:=1207913) (w:=179489) p557x3_4 p557x4_5
private theorem p557x5_6 : Sum (page 557) 160 32 58174 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p557x6_7 : Sum (page 557) 192 32 (-786716) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p557x5_7 : Sum (page 557) 160 64 (-728542) := join (a:=160) (n:=32) (m:=32) (z:=58174) (w:=(-786716)) p557x5_6 p557x6_7
private theorem p557x3_7 : Sum (page 557) 96 128 658860 := join (a:=96) (n:=64) (m:=64) (z:=1387402) (w:=(-728542)) p557x3_5 p557x5_7
private theorem p557x0_7 : Sum (page 557) 0 224 (-723057) := join (a:=0) (n:=96) (m:=128) (z:=(-1381917)) (w:=658860) p557x0_3 p557x3_7
private theorem p557x7_8 : Sum (page 557) 224 32 868412 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p557x8_9 : Sum (page 557) 256 32 704859 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p557x7_9 : Sum (page 557) 224 64 1573271 := join (a:=224) (n:=32) (m:=32) (z:=868412) (w:=704859) p557x7_8 p557x8_9
private theorem p557x9_10 : Sum (page 557) 288 32 (-1251096) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p557x10_11 : Sum (page 557) 320 32 (-403572) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p557x9_11 : Sum (page 557) 288 64 (-1654668) := join (a:=288) (n:=32) (m:=32) (z:=(-1251096)) (w:=(-403572)) p557x9_10 p557x10_11
private theorem p557x7_11 : Sum (page 557) 224 128 (-81397) := join (a:=224) (n:=64) (m:=64) (z:=1573271) (w:=(-1654668)) p557x7_9 p557x9_11
private theorem p557x11_12 : Sum (page 557) 352 32 751984 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p557x12_13 : Sum (page 557) 384 32 574825 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p557x11_13 : Sum (page 557) 352 64 1326809 := join (a:=352) (n:=32) (m:=32) (z:=751984) (w:=574825) p557x11_12 p557x12_13
private theorem p557x13_14 : Sum (page 557) 416 32 (-17887) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p557x14_15 : Sum (page 557) 448 32 (-399876) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p557x13_15 : Sum (page 557) 416 64 (-417763) := join (a:=416) (n:=32) (m:=32) (z:=(-17887)) (w:=(-399876)) p557x13_14 p557x14_15
private theorem p557x11_15 : Sum (page 557) 352 128 909046 := join (a:=352) (n:=64) (m:=64) (z:=1326809) (w:=(-417763)) p557x11_13 p557x13_15
private theorem p557x7_15 : Sum (page 557) 224 256 827649 := join (a:=224) (n:=128) (m:=128) (z:=(-81397)) (w:=909046) p557x7_11 p557x11_15
private theorem p557x0_15 : Sum (page 557) 0 480 104592 := join (a:=0) (n:=224) (m:=256) (z:=(-723057)) (w:=827649) p557x0_7 p557x7_15
private theorem p557x15_16 : Sum (page 557) 480 32 (-509291) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p557x16_17 : Sum (page 557) 512 32 435297 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p557x15_17 : Sum (page 557) 480 64 (-73994) := join (a:=480) (n:=32) (m:=32) (z:=(-509291)) (w:=435297) p557x15_16 p557x16_17
private theorem p557x17_18 : Sum (page 557) 544 32 (-522033) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p557x18_19 : Sum (page 557) 576 32 (-10344) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p557x17_19 : Sum (page 557) 544 64 (-532377) := join (a:=544) (n:=32) (m:=32) (z:=(-522033)) (w:=(-10344)) p557x17_18 p557x18_19
private theorem p557x15_19 : Sum (page 557) 480 128 (-606371) := join (a:=480) (n:=64) (m:=64) (z:=(-73994)) (w:=(-532377)) p557x15_17 p557x17_19
private theorem p557x19_20 : Sum (page 557) 608 32 872300 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p557x20_21 : Sum (page 557) 640 32 76163 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p557x19_21 : Sum (page 557) 608 64 948463 := join (a:=608) (n:=32) (m:=32) (z:=872300) (w:=76163) p557x19_20 p557x20_21
private theorem p557x21_22 : Sum (page 557) 672 32 (-108802) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p557x22_23 : Sum (page 557) 704 32 (-58692) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p557x21_23 : Sum (page 557) 672 64 (-167494) := join (a:=672) (n:=32) (m:=32) (z:=(-108802)) (w:=(-58692)) p557x21_22 p557x22_23
private theorem p557x19_23 : Sum (page 557) 608 128 780969 := join (a:=608) (n:=64) (m:=64) (z:=948463) (w:=(-167494)) p557x19_21 p557x21_23
private theorem p557x15_23 : Sum (page 557) 480 256 174598 := join (a:=480) (n:=128) (m:=128) (z:=(-606371)) (w:=780969) p557x15_19 p557x19_23
private theorem p557x23_24 : Sum (page 557) 736 32 (-179106) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p557x24_25 : Sum (page 557) 768 32 (-254306) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p557x23_25 : Sum (page 557) 736 64 (-433412) := join (a:=736) (n:=32) (m:=32) (z:=(-179106)) (w:=(-254306)) p557x23_24 p557x24_25
private theorem p557x25_26 : Sum (page 557) 800 32 (-182553) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p557x26_27 : Sum (page 557) 832 32 100353 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p557x25_27 : Sum (page 557) 800 64 (-82200) := join (a:=800) (n:=32) (m:=32) (z:=(-182553)) (w:=100353) p557x25_26 p557x26_27
private theorem p557x23_27 : Sum (page 557) 736 128 (-515612) := join (a:=736) (n:=64) (m:=64) (z:=(-433412)) (w:=(-82200)) p557x23_25 p557x25_27
private theorem p557x27_28 : Sum (page 557) 864 32 (-152435) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p557x28_29 : Sum (page 557) 896 32 113683 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p557x27_29 : Sum (page 557) 864 64 (-38752) := join (a:=864) (n:=32) (m:=32) (z:=(-152435)) (w:=113683) p557x27_28 p557x28_29
private theorem p557x29_30 : Sum (page 557) 928 32 525207 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p557x30_31 : Sum (page 557) 960 16 138643 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p557x29_31 : Sum (page 557) 928 48 663850 := join (a:=928) (n:=32) (m:=16) (z:=525207) (w:=138643) p557x29_30 p557x30_31
private theorem p557x27_31 : Sum (page 557) 864 112 625098 := join (a:=864) (n:=64) (m:=48) (z:=(-38752)) (w:=663850) p557x27_29 p557x29_31
private theorem p557x23_31 : Sum (page 557) 736 240 109486 := join (a:=736) (n:=128) (m:=112) (z:=(-515612)) (w:=625098) p557x23_27 p557x27_31
private theorem p557x15_31 : Sum (page 557) 480 496 284084 := join (a:=480) (n:=256) (m:=240) (z:=174598) (w:=109486) p557x15_23 p557x23_31
private theorem p557x0_31 : Sum (page 557) 0 976 388676 := join (a:=0) (n:=480) (m:=496) (z:=104592) (w:=284084) p557x0_15 p557x15_31
private theorem r557 : Mixed 557 558 := rect_one (certify (K:=1796) (blocks:=976) (s:=20813) (t:=388676) (by decide +kernel) s557x0_10 p557x0_31 (by decide +kernel))
private theorem g557 : Mixed 558 563 := from_sparse (skip_interval (n:=5) (w:=0x2018401a02) (by decide +kernel))
private theorem s563x0_1 : Sum (candidate 563) 1 192 6196 := checked (by decide +kernel)
private theorem s563x1_2 : Sum (candidate 563) 193 192 (-19264) := checked (by decide +kernel)
private theorem s563x0_2 : Sum (candidate 563) 1 384 (-13068) := join (a:=1) (n:=192) (m:=192) (z:=6196) (w:=(-19264)) s563x0_1 s563x1_2
private theorem s563x2_3 : Sum (candidate 563) 385 192 322 := checked (by decide +kernel)
private theorem s563x3_4 : Sum (candidate 563) 577 192 30552 := checked (by decide +kernel)
private theorem s563x4_5 : Sum (candidate 563) 769 192 (-40473) := checked (by decide +kernel)
private theorem s563x3_5 : Sum (candidate 563) 577 384 (-9921) := join (a:=577) (n:=192) (m:=192) (z:=30552) (w:=(-40473)) s563x3_4 s563x4_5
private theorem s563x2_5 : Sum (candidate 563) 385 576 (-9599) := join (a:=385) (n:=192) (m:=384) (z:=322) (w:=(-9921)) s563x2_3 s563x3_5
private theorem s563x0_5 : Sum (candidate 563) 1 960 (-22667) := join (a:=1) (n:=384) (m:=576) (z:=(-13068)) (w:=(-9599)) s563x0_2 s563x2_5
private theorem s563x5_6 : Sum (candidate 563) 961 192 38417 := checked (by decide +kernel)
private theorem s563x6_7 : Sum (candidate 563) 1153 192 (-20941) := checked (by decide +kernel)
private theorem s563x5_7 : Sum (candidate 563) 961 384 17476 := join (a:=961) (n:=192) (m:=192) (z:=38417) (w:=(-20941)) s563x5_6 s563x6_7
private theorem s563x7_8 : Sum (candidate 563) 1345 192 (-16138) := checked (by decide +kernel)
private theorem s563x8_9 : Sum (candidate 563) 1537 192 34804 := checked (by decide +kernel)
private theorem s563x9_10 : Sum (candidate 563) 1729 49 7029 := checked (by decide +kernel)
private theorem s563x8_10 : Sum (candidate 563) 1537 241 41833 := join (a:=1537) (n:=192) (m:=49) (z:=34804) (w:=7029) s563x8_9 s563x9_10
private theorem s563x7_10 : Sum (candidate 563) 1345 433 25695 := join (a:=1345) (n:=192) (m:=241) (z:=(-16138)) (w:=41833) s563x7_8 s563x8_10
private theorem s563x5_10 : Sum (candidate 563) 961 817 43171 := join (a:=961) (n:=384) (m:=433) (z:=17476) (w:=25695) s563x5_7 s563x7_10
private theorem s563x0_10 : Sum (candidate 563) 1 1777 20504 := join (a:=1) (n:=960) (m:=817) (z:=(-22667)) (w:=43171) s563x0_5 s563x5_10
private theorem p563x0_1 : Sum (page 563) 0 32 1636337 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p563x1_2 : Sum (page 563) 32 32 (-1318537) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p563x2_3 : Sum (page 563) 64 32 (-1684952) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p563x1_3 : Sum (page 563) 32 64 (-3003489) := join (a:=32) (n:=32) (m:=32) (z:=(-1318537)) (w:=(-1684952)) p563x1_2 p563x2_3
private theorem p563x0_3 : Sum (page 563) 0 96 (-1367152) := join (a:=0) (n:=32) (m:=64) (z:=1636337) (w:=(-3003489)) p563x0_1 p563x1_3
private theorem p563x3_4 : Sum (page 563) 96 32 1195013 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p563x4_5 : Sum (page 563) 128 32 177466 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p563x3_5 : Sum (page 563) 96 64 1372479 := join (a:=96) (n:=32) (m:=32) (z:=1195013) (w:=177466) p563x3_4 p563x4_5
private theorem p563x5_6 : Sum (page 563) 160 32 57561 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p563x6_7 : Sum (page 563) 192 32 (-778402) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p563x5_7 : Sum (page 563) 160 64 (-720841) := join (a:=160) (n:=32) (m:=32) (z:=57561) (w:=(-778402)) p563x5_6 p563x6_7
private theorem p563x3_7 : Sum (page 563) 96 128 651638 := join (a:=96) (n:=64) (m:=64) (z:=1372479) (w:=(-720841)) p563x3_5 p563x5_7
private theorem p563x0_7 : Sum (page 563) 0 224 (-715514) := join (a:=0) (n:=96) (m:=128) (z:=(-1367152)) (w:=651638) p563x0_3 p563x3_7
private theorem p563x7_8 : Sum (page 563) 224 32 859253 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p563x8_9 : Sum (page 563) 256 32 697274 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p563x7_9 : Sum (page 563) 224 64 1556527 := join (a:=224) (n:=32) (m:=32) (z:=859253) (w:=697274) p563x7_8 p563x8_9
private theorem p563x9_10 : Sum (page 563) 288 32 (-1237827) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p563x10_11 : Sum (page 563) 320 32 (-399355) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p563x9_11 : Sum (page 563) 288 64 (-1637182) := join (a:=288) (n:=32) (m:=32) (z:=(-1237827)) (w:=(-399355)) p563x9_10 p563x10_11
private theorem p563x7_11 : Sum (page 563) 224 128 (-80655) := join (a:=224) (n:=64) (m:=64) (z:=1556527) (w:=(-1637182)) p563x7_9 p563x9_11
private theorem p563x11_12 : Sum (page 563) 352 32 744050 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p563x12_13 : Sum (page 563) 384 32 568736 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p563x11_13 : Sum (page 563) 352 64 1312786 := join (a:=352) (n:=32) (m:=32) (z:=744050) (w:=568736) p563x11_12 p563x12_13
private theorem p563x13_14 : Sum (page 563) 416 32 (-17659) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p563x14_15 : Sum (page 563) 448 32 (-395539) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p563x13_15 : Sum (page 563) 416 64 (-413198) := join (a:=416) (n:=32) (m:=32) (z:=(-17659)) (w:=(-395539)) p563x13_14 p563x14_15
private theorem p563x11_15 : Sum (page 563) 352 128 899588 := join (a:=352) (n:=64) (m:=64) (z:=1312786) (w:=(-413198)) p563x11_13 p563x13_15
private theorem p563x7_15 : Sum (page 563) 224 256 818933 := join (a:=224) (n:=128) (m:=128) (z:=(-80655)) (w:=899588) p563x7_11 p563x11_15
private theorem p563x0_15 : Sum (page 563) 0 480 103419 := join (a:=0) (n:=224) (m:=256) (z:=(-715514)) (w:=818933) p563x0_7 p563x7_15
private theorem p563x15_16 : Sum (page 563) 480 32 (-503873) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p563x16_17 : Sum (page 563) 512 32 430692 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p563x15_17 : Sum (page 563) 480 64 (-73181) := join (a:=480) (n:=32) (m:=32) (z:=(-503873)) (w:=430692) p563x15_16 p563x16_17
private theorem p563x17_18 : Sum (page 563) 544 32 (-516452) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p563x18_19 : Sum (page 563) 576 32 (-10207) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p563x17_19 : Sum (page 563) 544 64 (-526659) := join (a:=544) (n:=32) (m:=32) (z:=(-516452)) (w:=(-10207)) p563x17_18 p563x18_19
private theorem p563x15_19 : Sum (page 563) 480 128 (-599840) := join (a:=480) (n:=64) (m:=64) (z:=(-73181)) (w:=(-526659)) p563x15_17 p563x17_19
private theorem p563x19_20 : Sum (page 563) 608 32 863012 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p563x20_21 : Sum (page 563) 640 32 75474 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p563x19_21 : Sum (page 563) 608 64 938486 := join (a:=608) (n:=32) (m:=32) (z:=863012) (w:=75474) p563x19_20 p563x20_21
private theorem p563x21_22 : Sum (page 563) 672 32 (-107625) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p563x22_23 : Sum (page 563) 704 32 (-58092) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p563x21_23 : Sum (page 563) 672 64 (-165717) := join (a:=672) (n:=32) (m:=32) (z:=(-107625)) (w:=(-58092)) p563x21_22 p563x22_23
private theorem p563x19_23 : Sum (page 563) 608 128 772769 := join (a:=608) (n:=64) (m:=64) (z:=938486) (w:=(-165717)) p563x19_21 p563x21_23
private theorem p563x15_23 : Sum (page 563) 480 256 172929 := join (a:=480) (n:=128) (m:=128) (z:=(-599840)) (w:=772769) p563x15_19 p563x19_23
private theorem p563x23_24 : Sum (page 563) 736 32 (-177251) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p563x24_25 : Sum (page 563) 768 32 (-251486) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p563x23_25 : Sum (page 563) 736 64 (-428737) := join (a:=736) (n:=32) (m:=32) (z:=(-177251)) (w:=(-251486)) p563x23_24 p563x24_25
private theorem p563x25_26 : Sum (page 563) 800 32 (-180568) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p563x26_27 : Sum (page 563) 832 32 99248 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p563x25_27 : Sum (page 563) 800 64 (-81320) := join (a:=800) (n:=32) (m:=32) (z:=(-180568)) (w:=99248) p563x25_26 p563x26_27
private theorem p563x23_27 : Sum (page 563) 736 128 (-510057) := join (a:=736) (n:=64) (m:=64) (z:=(-428737)) (w:=(-81320)) p563x23_25 p563x25_27
private theorem p563x27_28 : Sum (page 563) 864 32 (-150792) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p563x28_29 : Sum (page 563) 896 32 112462 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p563x27_29 : Sum (page 563) 864 64 (-38330) := join (a:=864) (n:=32) (m:=32) (z:=(-150792)) (w:=112462) p563x27_28 p563x28_29
private theorem p563x29_30 : Sum (page 563) 928 32 519598 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p563x30_31 : Sum (page 563) 960 16 137094 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p563x29_31 : Sum (page 563) 928 48 656692 := join (a:=928) (n:=32) (m:=16) (z:=519598) (w:=137094) p563x29_30 p563x30_31
private theorem p563x27_31 : Sum (page 563) 864 112 618362 := join (a:=864) (n:=64) (m:=48) (z:=(-38330)) (w:=656692) p563x27_29 p563x29_31
private theorem p563x23_31 : Sum (page 563) 736 240 108305 := join (a:=736) (n:=128) (m:=112) (z:=(-510057)) (w:=618362) p563x23_27 p563x27_31
private theorem p563x15_31 : Sum (page 563) 480 496 281234 := join (a:=480) (n:=256) (m:=240) (z:=172929) (w:=108305) p563x15_23 p563x23_31
private theorem p563x0_31 : Sum (page 563) 0 976 384653 := join (a:=0) (n:=480) (m:=496) (z:=103419) (w:=281234) p563x0_15 p563x15_31
private theorem r563 : Mixed 563 564 := rect_one (certify (K:=1777) (blocks:=976) (s:=20504) (t:=384653) (by decide +kernel) s563x0_10 p563x0_31 (by decide +kernel))
private theorem g563 : Mixed 564 569 := from_sparse (skip_interval (n:=5) (w:=0x8038080a04) (by decide +kernel))
private theorem s569x0_1 : Sum (candidate 569) 1 192 6548 := checked (by decide +kernel)
private theorem s569x1_2 : Sum (candidate 569) 193 192 (-17833) := checked (by decide +kernel)
private theorem s569x0_2 : Sum (candidate 569) 1 384 (-11285) := join (a:=1) (n:=192) (m:=192) (z:=6548) (w:=(-17833)) s569x0_1 s569x1_2
private theorem s569x2_3 : Sum (candidate 569) 385 192 1101 := checked (by decide +kernel)
private theorem s569x3_4 : Sum (candidate 569) 577 192 26206 := checked (by decide +kernel)
private theorem s569x4_5 : Sum (candidate 569) 769 192 (-35026) := checked (by decide +kernel)
private theorem s569x3_5 : Sum (candidate 569) 577 384 (-8820) := join (a:=577) (n:=192) (m:=192) (z:=26206) (w:=(-35026)) s569x3_4 s569x4_5
private theorem s569x2_5 : Sum (candidate 569) 385 576 (-7719) := join (a:=385) (n:=192) (m:=384) (z:=1101) (w:=(-8820)) s569x2_3 s569x3_5
private theorem s569x0_5 : Sum (candidate 569) 1 960 (-19004) := join (a:=1) (n:=384) (m:=576) (z:=(-11285)) (w:=(-7719)) s569x0_2 s569x2_5
private theorem s569x5_6 : Sum (candidate 569) 961 192 32266 := checked (by decide +kernel)
private theorem s569x6_7 : Sum (candidate 569) 1153 192 (-19802) := checked (by decide +kernel)
private theorem s569x5_7 : Sum (candidate 569) 961 384 12464 := join (a:=961) (n:=192) (m:=192) (z:=32266) (w:=(-19802)) s569x5_6 s569x6_7
private theorem s569x7_8 : Sum (candidate 569) 1345 192 (-13528) := checked (by decide +kernel)
private theorem s569x8_9 : Sum (candidate 569) 1537 192 35052 := checked (by decide +kernel)
private theorem s569x9_10 : Sum (candidate 569) 1729 30 5303 := checked (by decide +kernel)
private theorem s569x8_10 : Sum (candidate 569) 1537 222 40355 := join (a:=1537) (n:=192) (m:=30) (z:=35052) (w:=5303) s569x8_9 s569x9_10
private theorem s569x7_10 : Sum (candidate 569) 1345 414 26827 := join (a:=1345) (n:=192) (m:=222) (z:=(-13528)) (w:=40355) s569x7_8 s569x8_10
private theorem s569x5_10 : Sum (candidate 569) 961 798 39291 := join (a:=961) (n:=384) (m:=414) (z:=12464) (w:=26827) s569x5_7 s569x7_10
private theorem s569x0_10 : Sum (candidate 569) 1 1758 20287 := join (a:=1) (n:=960) (m:=798) (z:=(-19004)) (w:=39291) s569x0_5 s569x5_10
private theorem p569x0_1 : Sum (page 569) 0 32 1618989 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p569x1_2 : Sum (page 569) 32 32 (-1304630) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p569x2_3 : Sum (page 569) 64 32 (-1667121) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p569x1_3 : Sum (page 569) 32 64 (-2971751) := join (a:=32) (n:=32) (m:=32) (z:=(-1304630)) (w:=(-1667121)) p569x1_2 p569x2_3
private theorem p569x0_3 : Sum (page 569) 0 96 (-1352762) := join (a:=0) (n:=32) (m:=64) (z:=1618989) (w:=(-2971751)) p569x0_1 p569x1_3
private theorem p569x3_4 : Sum (page 569) 96 32 1182447 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p569x4_5 : Sum (page 569) 128 32 175659 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p569x3_5 : Sum (page 569) 96 64 1358106 := join (a:=96) (n:=32) (m:=32) (z:=1182447) (w:=175659) p569x3_4 p569x4_5
private theorem p569x5_6 : Sum (page 569) 160 32 56911 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p569x6_7 : Sum (page 569) 192 32 (-770160) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p569x5_7 : Sum (page 569) 160 64 (-713249) := join (a:=160) (n:=32) (m:=32) (z:=56911) (w:=(-770160)) p569x5_6 p569x6_7
private theorem p569x3_7 : Sum (page 569) 96 128 644857 := join (a:=96) (n:=64) (m:=64) (z:=1358106) (w:=(-713249)) p569x3_5 p569x5_7
private theorem p569x0_7 : Sum (page 569) 0 224 (-707905) := join (a:=0) (n:=96) (m:=128) (z:=(-1352762)) (w:=644857) p569x0_3 p569x3_7
private theorem p569x7_8 : Sum (page 569) 224 32 850140 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p569x8_9 : Sum (page 569) 256 32 689979 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p569x7_9 : Sum (page 569) 224 64 1540119 := join (a:=224) (n:=32) (m:=32) (z:=850140) (w:=689979) p569x7_8 p569x8_9
private theorem p569x9_10 : Sum (page 569) 288 32 (-1224769) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p569x10_11 : Sum (page 569) 320 32 (-395099) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p569x9_11 : Sum (page 569) 288 64 (-1619868) := join (a:=288) (n:=32) (m:=32) (z:=(-1224769)) (w:=(-395099)) p569x9_10 p569x10_11
private theorem p569x7_11 : Sum (page 569) 224 128 (-79749) := join (a:=224) (n:=64) (m:=64) (z:=1540119) (w:=(-1619868)) p569x7_9 p569x9_11
private theorem p569x11_12 : Sum (page 569) 352 32 736107 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p569x12_13 : Sum (page 569) 384 32 562663 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p569x11_13 : Sum (page 569) 352 64 1298770 := join (a:=352) (n:=32) (m:=32) (z:=736107) (w:=562663) p569x11_12 p569x12_13
private theorem p569x13_14 : Sum (page 569) 416 32 (-17515) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p569x14_15 : Sum (page 569) 448 32 (-391307) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p569x13_15 : Sum (page 569) 416 64 (-408822) := join (a:=416) (n:=32) (m:=32) (z:=(-17515)) (w:=(-391307)) p569x13_14 p569x14_15
private theorem p569x11_15 : Sum (page 569) 352 128 889948 := join (a:=352) (n:=64) (m:=64) (z:=1298770) (w:=(-408822)) p569x11_13 p569x13_15
private theorem p569x7_15 : Sum (page 569) 224 256 810199 := join (a:=224) (n:=128) (m:=128) (z:=(-79749)) (w:=889948) p569x7_11 p569x11_15
private theorem p569x0_15 : Sum (page 569) 0 480 102294 := join (a:=0) (n:=224) (m:=256) (z:=(-707905)) (w:=810199) p569x0_7 p569x7_15
private theorem p569x15_16 : Sum (page 569) 480 32 (-498493) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p569x16_17 : Sum (page 569) 512 32 426058 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p569x15_17 : Sum (page 569) 480 64 (-72435) := join (a:=480) (n:=32) (m:=32) (z:=(-498493)) (w:=426058) p569x15_16 p569x16_17
private theorem p569x17_18 : Sum (page 569) 544 32 (-511074) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p569x18_19 : Sum (page 569) 576 32 (-10114) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p569x17_19 : Sum (page 569) 544 64 (-521188) := join (a:=544) (n:=32) (m:=32) (z:=(-511074)) (w:=(-10114)) p569x17_18 p569x18_19
private theorem p569x15_19 : Sum (page 569) 480 128 (-593623) := join (a:=480) (n:=64) (m:=64) (z:=(-72435)) (w:=(-521188)) p569x15_17 p569x17_19
private theorem p569x19_20 : Sum (page 569) 608 32 853914 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p569x20_21 : Sum (page 569) 640 32 74624 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p569x19_21 : Sum (page 569) 608 64 928538 := join (a:=608) (n:=32) (m:=32) (z:=853914) (w:=74624) p569x19_20 p569x20_21
private theorem p569x21_22 : Sum (page 569) 672 32 (-106582) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p569x22_23 : Sum (page 569) 704 32 (-57388) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p569x21_23 : Sum (page 569) 672 64 (-163970) := join (a:=672) (n:=32) (m:=32) (z:=(-106582)) (w:=(-57388)) p569x21_22 p569x22_23
private theorem p569x19_23 : Sum (page 569) 608 128 764568 := join (a:=608) (n:=64) (m:=64) (z:=928538) (w:=(-163970)) p569x19_21 p569x21_23
private theorem p569x15_23 : Sum (page 569) 480 256 170945 := join (a:=480) (n:=128) (m:=128) (z:=(-593623)) (w:=764568) p569x15_19 p569x19_23
private theorem p569x23_24 : Sum (page 569) 736 32 (-175348) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p569x24_25 : Sum (page 569) 768 32 (-248838) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p569x23_25 : Sum (page 569) 736 64 (-424186) := join (a:=736) (n:=32) (m:=32) (z:=(-175348)) (w:=(-248838)) p569x23_24 p569x24_25
private theorem p569x25_26 : Sum (page 569) 800 32 (-178592) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p569x26_27 : Sum (page 569) 832 32 98239 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p569x25_27 : Sum (page 569) 800 64 (-80353) := join (a:=800) (n:=32) (m:=32) (z:=(-178592)) (w:=98239) p569x25_26 p569x26_27
private theorem p569x23_27 : Sum (page 569) 736 128 (-504539) := join (a:=736) (n:=64) (m:=64) (z:=(-424186)) (w:=(-80353)) p569x23_25 p569x25_27
private theorem p569x27_28 : Sum (page 569) 864 32 (-149169) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p569x28_29 : Sum (page 569) 896 32 111263 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p569x27_29 : Sum (page 569) 864 64 (-37906) := join (a:=864) (n:=32) (m:=32) (z:=(-149169)) (w:=111263) p569x27_28 p569x28_29
private theorem p569x29_30 : Sum (page 569) 928 32 514108 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p569x30_31 : Sum (page 569) 960 16 135636 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p569x29_31 : Sum (page 569) 928 48 649744 := join (a:=928) (n:=32) (m:=16) (z:=514108) (w:=135636) p569x29_30 p569x30_31
private theorem p569x27_31 : Sum (page 569) 864 112 611838 := join (a:=864) (n:=64) (m:=48) (z:=(-37906)) (w:=649744) p569x27_29 p569x29_31
private theorem p569x23_31 : Sum (page 569) 736 240 107299 := join (a:=736) (n:=128) (m:=112) (z:=(-504539)) (w:=611838) p569x23_27 p569x27_31
private theorem p569x15_31 : Sum (page 569) 480 496 278244 := join (a:=480) (n:=256) (m:=240) (z:=170945) (w:=107299) p569x15_23 p569x23_31
private theorem p569x0_31 : Sum (page 569) 0 976 380538 := join (a:=0) (n:=480) (m:=496) (z:=102294) (w:=278244) p569x0_15 p569x15_31
private theorem r569 : Mixed 569 570 := rect_one (certify (K:=1758) (blocks:=976) (s:=20287) (t:=380538) (by decide +kernel) s569x0_10 p569x0_31 (by decide +kernel))
private theorem g569 : Mixed 570 571 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s571x0_1 : Sum (candidate 571) 1 192 4996 := checked (by decide +kernel)
private theorem s571x1_2 : Sum (candidate 571) 193 192 (-16209) := checked (by decide +kernel)
private theorem s571x0_2 : Sum (candidate 571) 1 384 (-11213) := join (a:=1) (n:=192) (m:=192) (z:=4996) (w:=(-16209)) s571x0_1 s571x1_2
private theorem s571x2_3 : Sum (candidate 571) 385 192 1542 := checked (by decide +kernel)
private theorem s571x3_4 : Sum (candidate 571) 577 192 24904 := checked (by decide +kernel)
private theorem s571x4_5 : Sum (candidate 571) 769 192 (-33283) := checked (by decide +kernel)
private theorem s571x3_5 : Sum (candidate 571) 577 384 (-8379) := join (a:=577) (n:=192) (m:=192) (z:=24904) (w:=(-33283)) s571x3_4 s571x4_5
private theorem s571x2_5 : Sum (candidate 571) 385 576 (-6837) := join (a:=385) (n:=192) (m:=384) (z:=1542) (w:=(-8379)) s571x2_3 s571x3_5
private theorem s571x0_5 : Sum (candidate 571) 1 960 (-18050) := join (a:=1) (n:=384) (m:=576) (z:=(-11213)) (w:=(-6837)) s571x0_2 s571x2_5
private theorem s571x5_6 : Sum (candidate 571) 961 192 29889 := checked (by decide +kernel)
private theorem s571x6_7 : Sum (candidate 571) 1153 192 (-19090) := checked (by decide +kernel)
private theorem s571x5_7 : Sum (candidate 571) 961 384 10799 := join (a:=961) (n:=192) (m:=192) (z:=29889) (w:=(-19090)) s571x5_6 s571x6_7
private theorem s571x7_8 : Sum (candidate 571) 1345 192 (-13135) := checked (by decide +kernel)
private theorem s571x8_9 : Sum (candidate 571) 1537 192 36143 := checked (by decide +kernel)
private theorem s571x9_10 : Sum (candidate 571) 1729 24 4261 := checked (by decide +kernel)
private theorem s571x8_10 : Sum (candidate 571) 1537 216 40404 := join (a:=1537) (n:=192) (m:=24) (z:=36143) (w:=4261) s571x8_9 s571x9_10
private theorem s571x7_10 : Sum (candidate 571) 1345 408 27269 := join (a:=1345) (n:=192) (m:=216) (z:=(-13135)) (w:=40404) s571x7_8 s571x8_10
private theorem s571x5_10 : Sum (candidate 571) 961 792 38068 := join (a:=961) (n:=384) (m:=408) (z:=10799) (w:=27269) s571x5_7 s571x7_10
private theorem s571x0_10 : Sum (candidate 571) 1 1752 20018 := join (a:=1) (n:=960) (m:=792) (z:=(-18050)) (w:=38068) s571x0_5 s571x5_10
private theorem p571x0_1 : Sum (page 571) 0 32 1613365 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p571x1_2 : Sum (page 571) 32 32 (-1300111) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p571x2_3 : Sum (page 571) 64 32 (-1661330) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p571x1_3 : Sum (page 571) 32 64 (-2961441) := join (a:=32) (n:=32) (m:=32) (z:=(-1300111)) (w:=(-1661330)) p571x1_2 p571x2_3
private theorem p571x0_3 : Sum (page 571) 0 96 (-1348076) := join (a:=0) (n:=32) (m:=64) (z:=1613365) (w:=(-2961441)) p571x0_1 p571x1_3
private theorem p571x3_4 : Sum (page 571) 96 32 1178318 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p571x4_5 : Sum (page 571) 128 32 175105 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p571x3_5 : Sum (page 571) 96 64 1353423 := join (a:=96) (n:=32) (m:=32) (z:=1178318) (w:=175105) p571x3_4 p571x4_5
private theorem p571x5_6 : Sum (page 571) 160 32 56705 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p571x6_7 : Sum (page 571) 192 32 (-767513) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p571x5_7 : Sum (page 571) 160 64 (-710808) := join (a:=160) (n:=32) (m:=32) (z:=56705) (w:=(-767513)) p571x5_6 p571x6_7
private theorem p571x3_7 : Sum (page 571) 96 128 642615 := join (a:=96) (n:=64) (m:=64) (z:=1353423) (w:=(-710808)) p571x3_5 p571x5_7
private theorem p571x0_7 : Sum (page 571) 0 224 (-705461) := join (a:=0) (n:=96) (m:=128) (z:=(-1348076)) (w:=642615) p571x0_3 p571x3_7
private theorem p571x7_8 : Sum (page 571) 224 32 847219 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p571x8_9 : Sum (page 571) 256 32 687551 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p571x7_9 : Sum (page 571) 224 64 1534770 := join (a:=224) (n:=32) (m:=32) (z:=847219) (w:=687551) p571x7_8 p571x8_9
private theorem p571x9_10 : Sum (page 571) 288 32 (-1220505) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p571x10_11 : Sum (page 571) 320 32 (-393660) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p571x9_11 : Sum (page 571) 288 64 (-1614165) := join (a:=288) (n:=32) (m:=32) (z:=(-1220505)) (w:=(-393660)) p571x9_10 p571x10_11
private theorem p571x7_11 : Sum (page 571) 224 128 (-79395) := join (a:=224) (n:=64) (m:=64) (z:=1534770) (w:=(-1614165)) p571x7_9 p571x9_11
private theorem p571x11_12 : Sum (page 571) 352 32 733561 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p571x12_13 : Sum (page 571) 384 32 560812 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p571x11_13 : Sum (page 571) 352 64 1294373 := join (a:=352) (n:=32) (m:=32) (z:=733561) (w:=560812) p571x11_12 p571x12_13
private theorem p571x13_14 : Sum (page 571) 416 32 (-17372) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p571x14_15 : Sum (page 571) 448 32 (-389999) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p571x13_15 : Sum (page 571) 416 64 (-407371) := join (a:=416) (n:=32) (m:=32) (z:=(-17372)) (w:=(-389999)) p571x13_14 p571x14_15
private theorem p571x11_15 : Sum (page 571) 352 128 887002 := join (a:=352) (n:=64) (m:=64) (z:=1294373) (w:=(-407371)) p571x11_13 p571x13_15
private theorem p571x7_15 : Sum (page 571) 224 256 807607 := join (a:=224) (n:=128) (m:=128) (z:=(-79395)) (w:=887002) p571x7_11 p571x11_15
private theorem p571x0_15 : Sum (page 571) 0 480 102146 := join (a:=0) (n:=224) (m:=256) (z:=(-705461)) (w:=807607) p571x0_7 p571x7_15
private theorem p571x15_16 : Sum (page 571) 480 32 (-496765) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p571x16_17 : Sum (page 571) 512 32 424612 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p571x15_17 : Sum (page 571) 480 64 (-72153) := join (a:=480) (n:=32) (m:=32) (z:=(-496765)) (w:=424612) p571x15_16 p571x16_17
private theorem p571x17_18 : Sum (page 571) 544 32 (-509248) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p571x18_19 : Sum (page 571) 576 32 (-10058) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p571x17_19 : Sum (page 571) 544 64 (-519306) := join (a:=544) (n:=32) (m:=32) (z:=(-509248)) (w:=(-10058)) p571x17_18 p571x18_19
private theorem p571x15_19 : Sum (page 571) 480 128 (-591459) := join (a:=480) (n:=64) (m:=64) (z:=(-72153)) (w:=(-519306)) p571x15_17 p571x17_19
private theorem p571x19_20 : Sum (page 571) 608 32 850964 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p571x20_21 : Sum (page 571) 640 32 74361 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p571x19_21 : Sum (page 571) 608 64 925325 := join (a:=608) (n:=32) (m:=32) (z:=850964) (w:=74361) p571x19_20 p571x20_21
private theorem p571x21_22 : Sum (page 571) 672 32 (-106096) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p571x22_23 : Sum (page 571) 704 32 (-57248) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p571x21_23 : Sum (page 571) 672 64 (-163344) := join (a:=672) (n:=32) (m:=32) (z:=(-106096)) (w:=(-57248)) p571x21_22 p571x22_23
private theorem p571x19_23 : Sum (page 571) 608 128 761981 := join (a:=608) (n:=64) (m:=64) (z:=925325) (w:=(-163344)) p571x19_21 p571x21_23
private theorem p571x15_23 : Sum (page 571) 480 256 170522 := join (a:=480) (n:=128) (m:=128) (z:=(-591459)) (w:=761981) p571x15_19 p571x19_23
private theorem p571x23_24 : Sum (page 571) 736 32 (-174745) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p571x24_25 : Sum (page 571) 768 32 (-248027) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p571x23_25 : Sum (page 571) 736 64 (-422772) := join (a:=736) (n:=32) (m:=32) (z:=(-174745)) (w:=(-248027)) p571x23_24 p571x24_25
private theorem p571x25_26 : Sum (page 571) 800 32 (-177955) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p571x26_27 : Sum (page 571) 832 32 97863 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p571x25_27 : Sum (page 571) 800 64 (-80092) := join (a:=800) (n:=32) (m:=32) (z:=(-177955)) (w:=97863) p571x25_26 p571x26_27
private theorem p571x23_27 : Sum (page 571) 736 128 (-502864) := join (a:=736) (n:=64) (m:=64) (z:=(-422772)) (w:=(-80092)) p571x23_25 p571x25_27
private theorem p571x27_28 : Sum (page 571) 864 32 (-148613) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p571x28_29 : Sum (page 571) 896 32 110804 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p571x27_29 : Sum (page 571) 864 64 (-37809) := join (a:=864) (n:=32) (m:=32) (z:=(-148613)) (w:=110804) p571x27_28 p571x28_29
private theorem p571x29_30 : Sum (page 571) 928 32 512269 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p571x30_31 : Sum (page 571) 960 16 135175 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p571x29_31 : Sum (page 571) 928 48 647444 := join (a:=928) (n:=32) (m:=16) (z:=512269) (w:=135175) p571x29_30 p571x30_31
private theorem p571x27_31 : Sum (page 571) 864 112 609635 := join (a:=864) (n:=64) (m:=48) (z:=(-37809)) (w:=647444) p571x27_29 p571x29_31
private theorem p571x23_31 : Sum (page 571) 736 240 106771 := join (a:=736) (n:=128) (m:=112) (z:=(-502864)) (w:=609635) p571x23_27 p571x27_31
private theorem p571x15_31 : Sum (page 571) 480 496 277293 := join (a:=480) (n:=256) (m:=240) (z:=170522) (w:=106771) p571x15_23 p571x23_31
private theorem p571x0_31 : Sum (page 571) 0 976 379439 := join (a:=0) (n:=480) (m:=496) (z:=102146) (w:=277293) p571x0_15 p571x15_31
private theorem r571 : Mixed 571 572 := rect_one (certify (K:=1752) (blocks:=976) (s:=20018) (t:=379439) (by decide +kernel) s571x0_10 p571x0_31 (by decide +kernel))
private theorem g571 : Mixed 572 577 := from_sparse (skip_interval (n:=5) (w:=0x90b8080604) (by decide +kernel))
private theorem s577x0_1 : Sum (candidate 577) 1 192 4626 := checked (by decide +kernel)
private theorem s577x1_2 : Sum (candidate 577) 193 192 (-14322) := checked (by decide +kernel)
private theorem s577x0_2 : Sum (candidate 577) 1 384 (-9696) := join (a:=1) (n:=192) (m:=192) (z:=4626) (w:=(-14322)) s577x0_1 s577x1_2
private theorem s577x2_3 : Sum (candidate 577) 385 192 1500 := checked (by decide +kernel)
private theorem s577x3_4 : Sum (candidate 577) 577 192 21900 := checked (by decide +kernel)
private theorem s577x4_5 : Sum (candidate 577) 769 192 (-27722) := checked (by decide +kernel)
private theorem s577x3_5 : Sum (candidate 577) 577 384 (-5822) := join (a:=577) (n:=192) (m:=192) (z:=21900) (w:=(-27722)) s577x3_4 s577x4_5
private theorem s577x2_5 : Sum (candidate 577) 385 576 (-4322) := join (a:=385) (n:=192) (m:=384) (z:=1500) (w:=(-5822)) s577x2_3 s577x3_5
private theorem s577x0_5 : Sum (candidate 577) 1 960 (-14018) := join (a:=1) (n:=384) (m:=576) (z:=(-9696)) (w:=(-4322)) s577x0_2 s577x2_5
private theorem s577x5_6 : Sum (candidate 577) 961 192 22239 := checked (by decide +kernel)
private theorem s577x6_7 : Sum (candidate 577) 1153 192 (-16917) := checked (by decide +kernel)
private theorem s577x5_7 : Sum (candidate 577) 961 384 5322 := join (a:=961) (n:=192) (m:=192) (z:=22239) (w:=(-16917)) s577x5_6 s577x6_7
private theorem s577x7_8 : Sum (candidate 577) 1345 192 (-10994) := checked (by decide +kernel)
private theorem s577x8_9 : Sum (candidate 577) 1537 192 38732 := checked (by decide +kernel)
private theorem s577x9_10 : Sum (candidate 577) 1729 6 1321 := checked (by decide +kernel)
private theorem s577x8_10 : Sum (candidate 577) 1537 198 40053 := join (a:=1537) (n:=192) (m:=6) (z:=38732) (w:=1321) s577x8_9 s577x9_10
private theorem s577x7_10 : Sum (candidate 577) 1345 390 29059 := join (a:=1345) (n:=192) (m:=198) (z:=(-10994)) (w:=40053) s577x7_8 s577x8_10
private theorem s577x5_10 : Sum (candidate 577) 961 774 34381 := join (a:=961) (n:=384) (m:=390) (z:=5322) (w:=29059) s577x5_7 s577x7_10
private theorem s577x0_10 : Sum (candidate 577) 1 1734 20363 := join (a:=1) (n:=960) (m:=774) (z:=(-14018)) (w:=34381) s577x0_5 s577x5_10
private theorem p577x0_1 : Sum (page 577) 0 32 1596612 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p577x1_2 : Sum (page 577) 32 32 (-1286603) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p577x2_3 : Sum (page 577) 64 32 (-1643977) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p577x1_3 : Sum (page 577) 32 64 (-2930580) := join (a:=32) (n:=32) (m:=32) (z:=(-1286603)) (w:=(-1643977)) p577x1_2 p577x2_3
private theorem p577x0_3 : Sum (page 577) 0 96 (-1333968) := join (a:=0) (n:=32) (m:=64) (z:=1596612) (w:=(-2930580)) p577x0_1 p577x1_3
private theorem p577x3_4 : Sum (page 577) 96 32 1166027 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p577x4_5 : Sum (page 577) 128 32 173234 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p577x3_5 : Sum (page 577) 96 64 1339261 := join (a:=96) (n:=32) (m:=32) (z:=1166027) (w:=173234) p577x3_4 p577x4_5
private theorem p577x5_6 : Sum (page 577) 160 32 56114 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p577x6_7 : Sum (page 577) 192 32 (-759477) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p577x5_7 : Sum (page 577) 160 64 (-703363) := join (a:=160) (n:=32) (m:=32) (z:=56114) (w:=(-759477)) p577x5_6 p577x6_7
private theorem p577x3_7 : Sum (page 577) 96 128 635898 := join (a:=96) (n:=64) (m:=64) (z:=1339261) (w:=(-703363)) p577x3_5 p577x5_7
private theorem p577x0_7 : Sum (page 577) 0 224 (-698070) := join (a:=0) (n:=96) (m:=128) (z:=(-1333968)) (w:=635898) p577x0_3 p577x3_7
private theorem p577x7_8 : Sum (page 577) 224 32 838383 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p577x8_9 : Sum (page 577) 256 32 680335 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p577x7_9 : Sum (page 577) 224 64 1518718 := join (a:=224) (n:=32) (m:=32) (z:=838383) (w:=680335) p577x7_8 p577x8_9
private theorem p577x9_10 : Sum (page 577) 288 32 (-1207836) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p577x10_11 : Sum (page 577) 320 32 (-389586) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p577x9_11 : Sum (page 577) 288 64 (-1597422) := join (a:=288) (n:=32) (m:=32) (z:=(-1207836)) (w:=(-389586)) p577x9_10 p577x10_11
private theorem p577x7_11 : Sum (page 577) 224 128 (-78704) := join (a:=224) (n:=64) (m:=64) (z:=1518718) (w:=(-1597422)) p577x7_9 p577x9_11
private theorem p577x11_12 : Sum (page 577) 352 32 725901 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p577x12_13 : Sum (page 577) 384 32 554909 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p577x11_13 : Sum (page 577) 352 64 1280810 := join (a:=352) (n:=32) (m:=32) (z:=725901) (w:=554909) p577x11_12 p577x12_13
private theorem p577x13_14 : Sum (page 577) 416 32 (-17305) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p577x14_15 : Sum (page 577) 448 32 (-386045) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p577x13_15 : Sum (page 577) 416 64 (-403350) := join (a:=416) (n:=32) (m:=32) (z:=(-17305)) (w:=(-386045)) p577x13_14 p577x14_15
private theorem p577x11_15 : Sum (page 577) 352 128 877460 := join (a:=352) (n:=64) (m:=64) (z:=1280810) (w:=(-403350)) p577x11_13 p577x13_15
private theorem p577x7_15 : Sum (page 577) 224 256 798756 := join (a:=224) (n:=128) (m:=128) (z:=(-78704)) (w:=877460) p577x7_11 p577x11_15
private theorem p577x0_15 : Sum (page 577) 0 480 100686 := join (a:=0) (n:=224) (m:=256) (z:=(-698070)) (w:=798756) p577x0_7 p577x7_15
private theorem p577x15_16 : Sum (page 577) 480 32 (-491670) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p577x16_17 : Sum (page 577) 512 32 420195 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p577x15_17 : Sum (page 577) 480 64 (-71475) := join (a:=480) (n:=32) (m:=32) (z:=(-491670)) (w:=420195) p577x15_16 p577x16_17
private theorem p577x17_18 : Sum (page 577) 544 32 (-503948) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p577x18_19 : Sum (page 577) 576 32 (-9940) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p577x17_19 : Sum (page 577) 544 64 (-513888) := join (a:=544) (n:=32) (m:=32) (z:=(-503948)) (w:=(-9940)) p577x17_18 p577x18_19
private theorem p577x15_19 : Sum (page 577) 480 128 (-585363) := join (a:=480) (n:=64) (m:=64) (z:=(-71475)) (w:=(-513888)) p577x15_17 p577x17_19
private theorem p577x19_20 : Sum (page 577) 608 32 842066 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p577x20_21 : Sum (page 577) 640 32 73542 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p577x19_21 : Sum (page 577) 608 64 915608 := join (a:=608) (n:=32) (m:=32) (z:=842066) (w:=73542) p577x19_20 p577x20_21
private theorem p577x21_22 : Sum (page 577) 672 32 (-105101) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p577x22_23 : Sum (page 577) 704 32 (-56666) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p577x21_23 : Sum (page 577) 672 64 (-161767) := join (a:=672) (n:=32) (m:=32) (z:=(-105101)) (w:=(-56666)) p577x21_22 p577x22_23
private theorem p577x19_23 : Sum (page 577) 608 128 753841 := join (a:=608) (n:=64) (m:=64) (z:=915608) (w:=(-161767)) p577x19_21 p577x21_23
private theorem p577x15_23 : Sum (page 577) 480 256 168478 := join (a:=480) (n:=128) (m:=128) (z:=(-585363)) (w:=753841) p577x15_19 p577x19_23
private theorem p577x23_24 : Sum (page 577) 736 32 (-172914) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p577x24_25 : Sum (page 577) 768 32 (-245433) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p577x23_25 : Sum (page 577) 736 64 (-418347) := join (a:=736) (n:=32) (m:=32) (z:=(-172914)) (w:=(-245433)) p577x23_24 p577x24_25
private theorem p577x25_26 : Sum (page 577) 800 32 (-176110) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p577x26_27 : Sum (page 577) 832 32 96812 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p577x25_27 : Sum (page 577) 800 64 (-79298) := join (a:=800) (n:=32) (m:=32) (z:=(-176110)) (w:=96812) p577x25_26 p577x26_27
private theorem p577x23_27 : Sum (page 577) 736 128 (-497645) := join (a:=736) (n:=64) (m:=64) (z:=(-418347)) (w:=(-79298)) p577x23_25 p577x25_27
private theorem p577x27_28 : Sum (page 577) 864 32 (-147083) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p577x28_29 : Sum (page 577) 896 32 109679 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p577x27_29 : Sum (page 577) 864 64 (-37404) := join (a:=864) (n:=32) (m:=32) (z:=(-147083)) (w:=109679) p577x27_28 p577x28_29
private theorem p577x29_30 : Sum (page 577) 928 32 507002 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p577x30_31 : Sum (page 577) 960 16 133873 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p577x29_31 : Sum (page 577) 928 48 640875 := join (a:=928) (n:=32) (m:=16) (z:=507002) (w:=133873) p577x29_30 p577x30_31
private theorem p577x27_31 : Sum (page 577) 864 112 603471 := join (a:=864) (n:=64) (m:=48) (z:=(-37404)) (w:=640875) p577x27_29 p577x29_31
private theorem p577x23_31 : Sum (page 577) 736 240 105826 := join (a:=736) (n:=128) (m:=112) (z:=(-497645)) (w:=603471) p577x23_27 p577x27_31
private theorem p577x15_31 : Sum (page 577) 480 496 274304 := join (a:=480) (n:=256) (m:=240) (z:=168478) (w:=105826) p577x15_23 p577x23_31
private theorem p577x0_31 : Sum (page 577) 0 976 374990 := join (a:=0) (n:=480) (m:=496) (z:=100686) (w:=274304) p577x0_15 p577x15_31
private theorem r577 : Mixed 577 578 := rect_one (certify (K:=1734) (blocks:=976) (s:=20363) (t:=374990) (by decide +kernel) s577x0_10 p577x0_31 (by decide +kernel))
private theorem g577 : Mixed 578 587 := from_sparse (skip_interval (n:=9) (w:=0x2048201602038100602) (by decide +kernel))
private theorem s587x0_1 : Sum (candidate 587) 1 192 2856 := checked (by decide +kernel)
private theorem s587x1_2 : Sum (candidate 587) 193 192 (-10535) := checked (by decide +kernel)
private theorem s587x0_2 : Sum (candidate 587) 1 384 (-7679) := join (a:=1) (n:=192) (m:=192) (z:=2856) (w:=(-10535)) s587x0_1 s587x1_2
private theorem s587x2_3 : Sum (candidate 587) 385 192 541 := checked (by decide +kernel)
private theorem s587x3_4 : Sum (candidate 587) 577 192 18854 := checked (by decide +kernel)
private theorem s587x2_4 : Sum (candidate 587) 385 384 19395 := join (a:=385) (n:=192) (m:=192) (z:=541) (w:=18854) s587x2_3 s587x3_4
private theorem s587x0_4 : Sum (candidate 587) 1 768 11716 := join (a:=1) (n:=384) (m:=384) (z:=(-7679)) (w:=19395) s587x0_2 s587x2_4
private theorem s587x4_5 : Sum (candidate 587) 769 192 (-17850) := checked (by decide +kernel)
private theorem s587x5_6 : Sum (candidate 587) 961 192 9593 := checked (by decide +kernel)
private theorem s587x4_6 : Sum (candidate 587) 769 384 (-8257) := join (a:=769) (n:=192) (m:=192) (z:=(-17850)) (w:=9593) s587x4_5 s587x5_6
private theorem s587x6_7 : Sum (candidate 587) 1153 192 (-16268) := checked (by decide +kernel)
private theorem s587x7_8 : Sum (candidate 587) 1345 192 (-5889) := checked (by decide +kernel)
private theorem s587x8_9 : Sum (candidate 587) 1537 182 41867 := checked (by decide +kernel)
private theorem s587x7_9 : Sum (candidate 587) 1345 374 35978 := join (a:=1345) (n:=192) (m:=182) (z:=(-5889)) (w:=41867) s587x7_8 s587x8_9
private theorem s587x6_9 : Sum (candidate 587) 1153 566 19710 := join (a:=1153) (n:=192) (m:=374) (z:=(-16268)) (w:=35978) s587x6_7 s587x7_9
private theorem s587x4_9 : Sum (candidate 587) 769 950 11453 := join (a:=769) (n:=384) (m:=566) (z:=(-8257)) (w:=19710) s587x4_6 s587x6_9
private theorem s587x0_9 : Sum (candidate 587) 1 1718 23169 := join (a:=1) (n:=768) (m:=950) (z:=11716) (w:=11453) s587x0_4 s587x4_9
private theorem p587x0_1 : Sum (page 587) 0 32 1569362 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p587x1_2 : Sum (page 587) 32 32 (-1264679) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p587x2_3 : Sum (page 587) 64 32 (-1616024) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p587x1_3 : Sum (page 587) 32 64 (-2880703) := join (a:=32) (n:=32) (m:=32) (z:=(-1264679)) (w:=(-1616024)) p587x1_2 p587x2_3
private theorem p587x0_3 : Sum (page 587) 0 96 (-1311341) := join (a:=0) (n:=32) (m:=64) (z:=1569362) (w:=(-2880703)) p587x0_1 p587x1_3
private theorem p587x3_4 : Sum (page 587) 96 32 1146147 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p587x4_5 : Sum (page 587) 128 32 170341 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p587x3_5 : Sum (page 587) 96 64 1316488 := join (a:=96) (n:=32) (m:=32) (z:=1146147) (w:=170341) p587x3_4 p587x4_5
private theorem p587x5_6 : Sum (page 587) 160 32 55228 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p587x6_7 : Sum (page 587) 192 32 (-746515) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p587x5_7 : Sum (page 587) 160 64 (-691287) := join (a:=160) (n:=32) (m:=32) (z:=55228) (w:=(-746515)) p587x5_6 p587x6_7
private theorem p587x3_7 : Sum (page 587) 96 128 625201 := join (a:=96) (n:=64) (m:=64) (z:=1316488) (w:=(-691287)) p587x3_5 p587x5_7
private theorem p587x0_7 : Sum (page 587) 0 224 (-686140) := join (a:=0) (n:=96) (m:=128) (z:=(-1311341)) (w:=625201) p587x0_3 p587x3_7
private theorem p587x7_8 : Sum (page 587) 224 32 824121 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p587x8_9 : Sum (page 587) 256 32 668780 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p587x7_9 : Sum (page 587) 224 64 1492901 := join (a:=224) (n:=32) (m:=32) (z:=824121) (w:=668780) p587x7_8 p587x8_9
private theorem p587x9_10 : Sum (page 587) 288 32 (-1187218) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p587x10_11 : Sum (page 587) 320 32 (-382897) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p587x9_11 : Sum (page 587) 288 64 (-1570115) := join (a:=288) (n:=32) (m:=32) (z:=(-1187218)) (w:=(-382897)) p587x9_10 p587x10_11
private theorem p587x7_11 : Sum (page 587) 224 128 (-77214) := join (a:=224) (n:=64) (m:=64) (z:=1492901) (w:=(-1570115)) p587x7_9 p587x9_11
private theorem p587x11_12 : Sum (page 587) 352 32 713601 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p587x12_13 : Sum (page 587) 384 32 545460 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p587x11_13 : Sum (page 587) 352 64 1259061 := join (a:=352) (n:=32) (m:=32) (z:=713601) (w:=545460) p587x11_12 p587x12_13
private theorem p587x13_14 : Sum (page 587) 416 32 (-17000) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p587x14_15 : Sum (page 587) 448 32 (-379449) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p587x13_15 : Sum (page 587) 416 64 (-396449) := join (a:=416) (n:=32) (m:=32) (z:=(-17000)) (w:=(-379449)) p587x13_14 p587x14_15
private theorem p587x11_15 : Sum (page 587) 352 128 862612 := join (a:=352) (n:=64) (m:=64) (z:=1259061) (w:=(-396449)) p587x11_13 p587x13_15
private theorem p587x7_15 : Sum (page 587) 224 256 785398 := join (a:=224) (n:=128) (m:=128) (z:=(-77214)) (w:=862612) p587x7_11 p587x11_15
private theorem p587x0_15 : Sum (page 587) 0 480 99258 := join (a:=0) (n:=224) (m:=256) (z:=(-686140)) (w:=785398) p587x0_7 p587x7_15
private theorem p587x15_16 : Sum (page 587) 480 32 (-483285) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p587x16_17 : Sum (page 587) 512 32 413014 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p587x15_17 : Sum (page 587) 480 64 (-70271) := join (a:=480) (n:=32) (m:=32) (z:=(-483285)) (w:=413014) p587x15_16 p587x16_17
private theorem p587x17_18 : Sum (page 587) 544 32 (-495319) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p587x18_19 : Sum (page 587) 576 32 (-9732) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p587x17_19 : Sum (page 587) 544 64 (-505051) := join (a:=544) (n:=32) (m:=32) (z:=(-495319)) (w:=(-9732)) p587x17_18 p587x18_19
private theorem p587x15_19 : Sum (page 587) 480 128 (-575322) := join (a:=480) (n:=64) (m:=64) (z:=(-70271)) (w:=(-505051)) p587x15_17 p587x17_19
private theorem p587x19_20 : Sum (page 587) 608 32 827771 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p587x20_21 : Sum (page 587) 640 32 72256 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p587x19_21 : Sum (page 587) 608 64 900027 := join (a:=608) (n:=32) (m:=32) (z:=827771) (w:=72256) p587x19_20 p587x20_21
private theorem p587x21_22 : Sum (page 587) 672 32 (-103226) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p587x22_23 : Sum (page 587) 704 32 (-55757) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p587x21_23 : Sum (page 587) 672 64 (-158983) := join (a:=672) (n:=32) (m:=32) (z:=(-103226)) (w:=(-55757)) p587x21_22 p587x22_23
private theorem p587x19_23 : Sum (page 587) 608 128 741044 := join (a:=608) (n:=64) (m:=64) (z:=900027) (w:=(-158983)) p587x19_21 p587x21_23
private theorem p587x15_23 : Sum (page 587) 480 256 165722 := join (a:=480) (n:=128) (m:=128) (z:=(-575322)) (w:=741044) p587x15_19 p587x19_23
private theorem p587x23_24 : Sum (page 587) 736 32 (-170007) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p587x24_25 : Sum (page 587) 768 32 (-241249) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p587x23_25 : Sum (page 587) 736 64 (-411256) := join (a:=736) (n:=32) (m:=32) (z:=(-170007)) (w:=(-241249)) p587x23_24 p587x24_25
private theorem p587x25_26 : Sum (page 587) 800 32 (-173099) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p587x26_27 : Sum (page 587) 832 32 95223 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p587x25_27 : Sum (page 587) 800 64 (-77876) := join (a:=800) (n:=32) (m:=32) (z:=(-173099)) (w:=95223) p587x25_26 p587x26_27
private theorem p587x23_27 : Sum (page 587) 736 128 (-489132) := join (a:=736) (n:=64) (m:=64) (z:=(-411256)) (w:=(-77876)) p587x23_25 p587x25_27
private theorem p587x27_28 : Sum (page 587) 864 32 (-144638) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p587x28_29 : Sum (page 587) 896 32 107882 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p587x27_29 : Sum (page 587) 864 64 (-36756) := join (a:=864) (n:=32) (m:=32) (z:=(-144638)) (w:=107882) p587x27_28 p587x28_29
private theorem p587x29_30 : Sum (page 587) 928 32 498291 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p587x30_31 : Sum (page 587) 960 8 174103 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p587x29_31 : Sum (page 587) 928 40 672394 := join (a:=928) (n:=32) (m:=8) (z:=498291) (w:=174103) p587x29_30 p587x30_31
private theorem p587x27_31 : Sum (page 587) 864 104 635638 := join (a:=864) (n:=64) (m:=40) (z:=(-36756)) (w:=672394) p587x27_29 p587x29_31
private theorem p587x23_31 : Sum (page 587) 736 232 146506 := join (a:=736) (n:=128) (m:=104) (z:=(-489132)) (w:=635638) p587x23_27 p587x27_31
private theorem p587x15_31 : Sum (page 587) 480 488 312228 := join (a:=480) (n:=256) (m:=232) (z:=165722) (w:=146506) p587x15_23 p587x23_31
private theorem p587x0_31 : Sum (page 587) 0 968 411486 := join (a:=0) (n:=480) (m:=488) (z:=99258) (w:=312228) p587x0_15 p587x15_31
private theorem r587 : Mixed 587 588 := rect_one (certify (K:=1718) (blocks:=968) (s:=23169) (t:=411486) (by decide +kernel) s587x0_9 p587x0_31 (by decide +kernel))
private theorem g587 : Mixed 588 593 := from_sparse (skip_interval (n:=5) (w:=0x10018082604) (by decide +kernel))
private theorem s593x0_1 : Sum (candidate 593) 1 192 1595 := checked (by decide +kernel)
private theorem s593x1_2 : Sum (candidate 593) 193 192 (-7134) := checked (by decide +kernel)
private theorem s593x0_2 : Sum (candidate 593) 1 384 (-5539) := join (a:=1) (n:=192) (m:=192) (z:=1595) (w:=(-7134)) s593x0_1 s593x1_2
private theorem s593x2_3 : Sum (candidate 593) 385 192 (-1434) := checked (by decide +kernel)
private theorem s593x3_4 : Sum (candidate 593) 577 192 16514 := checked (by decide +kernel)
private theorem s593x2_4 : Sum (candidate 593) 385 384 15080 := join (a:=385) (n:=192) (m:=192) (z:=(-1434)) (w:=16514) s593x2_3 s593x3_4
private theorem s593x0_4 : Sum (candidate 593) 1 768 9541 := join (a:=1) (n:=384) (m:=384) (z:=(-5539)) (w:=15080) s593x0_2 s593x2_4
private theorem s593x4_5 : Sum (candidate 593) 769 192 (-11664) := checked (by decide +kernel)
private theorem s593x5_6 : Sum (candidate 593) 961 192 4764 := checked (by decide +kernel)
private theorem s593x4_6 : Sum (candidate 593) 769 384 (-6900) := join (a:=769) (n:=192) (m:=192) (z:=(-11664)) (w:=4764) s593x4_5 s593x5_6
private theorem s593x6_7 : Sum (candidate 593) 1153 192 (-16926) := checked (by decide +kernel)
private theorem s593x7_8 : Sum (candidate 593) 1345 192 (-1529) := checked (by decide +kernel)
private theorem s593x8_9 : Sum (candidate 593) 1537 174 40619 := checked (by decide +kernel)
private theorem s593x7_9 : Sum (candidate 593) 1345 366 39090 := join (a:=1345) (n:=192) (m:=174) (z:=(-1529)) (w:=40619) s593x7_8 s593x8_9
private theorem s593x6_9 : Sum (candidate 593) 1153 558 22164 := join (a:=1153) (n:=192) (m:=366) (z:=(-16926)) (w:=39090) s593x6_7 s593x7_9
private theorem s593x4_9 : Sum (candidate 593) 769 942 15264 := join (a:=769) (n:=384) (m:=558) (z:=(-6900)) (w:=22164) s593x4_6 s593x6_9
private theorem s593x0_9 : Sum (candidate 593) 1 1710 24805 := join (a:=1) (n:=768) (m:=942) (z:=9541) (w:=15264) s593x0_4 s593x4_9
private theorem p593x0_1 : Sum (page 593) 0 32 1553479 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p593x1_2 : Sum (page 593) 32 32 (-1251849) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p593x2_3 : Sum (page 593) 64 32 (-1599592) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p593x1_3 : Sum (page 593) 32 64 (-2851441) := join (a:=32) (n:=32) (m:=32) (z:=(-1251849)) (w:=(-1599592)) p593x1_2 p593x2_3
private theorem p593x0_3 : Sum (page 593) 0 96 (-1297962) := join (a:=0) (n:=32) (m:=64) (z:=1553479) (w:=(-2851441)) p593x0_1 p593x1_3
private theorem p593x3_4 : Sum (page 593) 96 32 1134540 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p593x4_5 : Sum (page 593) 128 32 168551 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p593x3_5 : Sum (page 593) 96 64 1303091 := join (a:=96) (n:=32) (m:=32) (z:=1134540) (w:=168551) p593x3_4 p593x4_5
private theorem p593x5_6 : Sum (page 593) 160 32 54599 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p593x6_7 : Sum (page 593) 192 32 (-739059) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p593x5_7 : Sum (page 593) 160 64 (-684460) := join (a:=160) (n:=32) (m:=32) (z:=54599) (w:=(-739059)) p593x5_6 p593x6_7
private theorem p593x3_7 : Sum (page 593) 96 128 618631 := join (a:=96) (n:=64) (m:=64) (z:=1303091) (w:=(-684460)) p593x3_5 p593x5_7
private theorem p593x0_7 : Sum (page 593) 0 224 (-679331) := join (a:=0) (n:=96) (m:=128) (z:=(-1297962)) (w:=618631) p593x0_3 p593x3_7
private theorem p593x7_8 : Sum (page 593) 224 32 815761 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p593x8_9 : Sum (page 593) 256 32 662026 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p593x7_9 : Sum (page 593) 224 64 1477787 := join (a:=224) (n:=32) (m:=32) (z:=815761) (w:=662026) p593x7_8 p593x8_9
private theorem p593x9_10 : Sum (page 593) 288 32 (-1175263) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p593x10_11 : Sum (page 593) 320 32 (-379131) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p593x9_11 : Sum (page 593) 288 64 (-1554394) := join (a:=288) (n:=32) (m:=32) (z:=(-1175263)) (w:=(-379131)) p593x9_10 p593x10_11
private theorem p593x7_11 : Sum (page 593) 224 128 (-76607) := join (a:=224) (n:=64) (m:=64) (z:=1477787) (w:=(-1554394)) p593x7_9 p593x9_11
private theorem p593x11_12 : Sum (page 593) 352 32 706361 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p593x12_13 : Sum (page 593) 384 32 540026 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p593x11_13 : Sum (page 593) 352 64 1246387 := join (a:=352) (n:=32) (m:=32) (z:=706361) (w:=540026) p593x11_12 p593x12_13
private theorem p593x13_14 : Sum (page 593) 416 32 (-16871) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p593x14_15 : Sum (page 593) 448 32 (-375487) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p593x13_15 : Sum (page 593) 416 64 (-392358) := join (a:=416) (n:=32) (m:=32) (z:=(-16871)) (w:=(-375487)) p593x13_14 p593x14_15
private theorem p593x11_15 : Sum (page 593) 352 128 854029 := join (a:=352) (n:=64) (m:=64) (z:=1246387) (w:=(-392358)) p593x11_13 p593x13_15
private theorem p593x7_15 : Sum (page 593) 224 256 777422 := join (a:=224) (n:=128) (m:=128) (z:=(-76607)) (w:=854029) p593x7_11 p593x11_15
private theorem p593x0_15 : Sum (page 593) 0 480 98091 := join (a:=0) (n:=224) (m:=256) (z:=(-679331)) (w:=777422) p593x0_7 p593x7_15
private theorem p593x15_16 : Sum (page 593) 480 32 (-478398) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p593x16_17 : Sum (page 593) 512 32 408933 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p593x15_17 : Sum (page 593) 480 64 (-69465) := join (a:=480) (n:=32) (m:=32) (z:=(-478398)) (w:=408933) p593x15_16 p593x16_17
private theorem p593x17_18 : Sum (page 593) 544 32 (-490335) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p593x18_19 : Sum (page 593) 576 32 (-9655) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p593x17_19 : Sum (page 593) 544 64 (-499990) := join (a:=544) (n:=32) (m:=32) (z:=(-490335)) (w:=(-9655)) p593x17_18 p593x18_19
private theorem p593x15_19 : Sum (page 593) 480 128 (-569455) := join (a:=480) (n:=64) (m:=64) (z:=(-69465)) (w:=(-499990)) p593x15_17 p593x17_19
private theorem p593x19_20 : Sum (page 593) 608 32 819349 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p593x20_21 : Sum (page 593) 640 32 71580 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p593x19_21 : Sum (page 593) 608 64 890929 := join (a:=608) (n:=32) (m:=32) (z:=819349) (w:=71580) p593x19_20 p593x20_21
private theorem p593x21_22 : Sum (page 593) 672 32 (-102185) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p593x22_23 : Sum (page 593) 704 32 (-55155) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p593x21_23 : Sum (page 593) 672 64 (-157340) := join (a:=672) (n:=32) (m:=32) (z:=(-102185)) (w:=(-55155)) p593x21_22 p593x22_23
private theorem p593x19_23 : Sum (page 593) 608 128 733589 := join (a:=608) (n:=64) (m:=64) (z:=890929) (w:=(-157340)) p593x19_21 p593x21_23
private theorem p593x15_23 : Sum (page 593) 480 256 164134 := join (a:=480) (n:=128) (m:=128) (z:=(-569455)) (w:=733589) p593x15_19 p593x19_23
private theorem p593x23_24 : Sum (page 593) 736 32 (-168268) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p593x24_25 : Sum (page 593) 768 32 (-238796) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p593x23_25 : Sum (page 593) 736 64 (-407064) := join (a:=736) (n:=32) (m:=32) (z:=(-168268)) (w:=(-238796)) p593x23_24 p593x24_25
private theorem p593x25_26 : Sum (page 593) 800 32 (-171386) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p593x26_27 : Sum (page 593) 832 32 94279 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p593x25_27 : Sum (page 593) 800 64 (-77107) := join (a:=800) (n:=32) (m:=32) (z:=(-171386)) (w:=94279) p593x25_26 p593x26_27
private theorem p593x23_27 : Sum (page 593) 736 128 (-484171) := join (a:=736) (n:=64) (m:=64) (z:=(-407064)) (w:=(-77107)) p593x23_25 p593x25_27
private theorem p593x27_28 : Sum (page 593) 864 32 (-143097) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p593x28_29 : Sum (page 593) 896 32 106812 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p593x27_29 : Sum (page 593) 864 64 (-36285) := join (a:=864) (n:=32) (m:=32) (z:=(-143097)) (w:=106812) p593x27_28 p593x28_29
private theorem p593x29_30 : Sum (page 593) 928 32 493245 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p593x30_31 : Sum (page 593) 960 3 46272 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p593x29_31 : Sum (page 593) 928 35 539517 := join (a:=928) (n:=32) (m:=3) (z:=493245) (w:=46272) p593x29_30 p593x30_31
private theorem p593x27_31 : Sum (page 593) 864 99 503232 := join (a:=864) (n:=64) (m:=35) (z:=(-36285)) (w:=539517) p593x27_29 p593x29_31
private theorem p593x23_31 : Sum (page 593) 736 227 19061 := join (a:=736) (n:=128) (m:=99) (z:=(-484171)) (w:=503232) p593x23_27 p593x27_31
private theorem p593x15_31 : Sum (page 593) 480 483 183195 := join (a:=480) (n:=256) (m:=227) (z:=164134) (w:=19061) p593x15_23 p593x23_31
private theorem p593x0_31 : Sum (page 593) 0 963 281286 := join (a:=0) (n:=480) (m:=483) (z:=98091) (w:=183195) p593x0_15 p593x15_31
private theorem r593 : Mixed 593 594 := rect_one (certify (K:=1710) (blocks:=963) (s:=24805) (t:=281286) (by decide +kernel) s593x0_9 p593x0_31 (by decide +kernel))
private theorem g593 : Mixed 594 599 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s599x0_1 : Sum (candidate 599) 1 192 395 := checked (by decide +kernel)
private theorem s599x1_2 : Sum (candidate 599) 193 192 (-3482) := checked (by decide +kernel)
private theorem s599x0_2 : Sum (candidate 599) 1 384 (-3087) := join (a:=1) (n:=192) (m:=192) (z:=395) (w:=(-3482)) s599x0_1 s599x1_2
private theorem s599x2_3 : Sum (candidate 599) 385 192 (-3719) := checked (by decide +kernel)
private theorem s599x3_4 : Sum (candidate 599) 577 192 13988 := checked (by decide +kernel)
private theorem s599x2_4 : Sum (candidate 599) 385 384 10269 := join (a:=385) (n:=192) (m:=192) (z:=(-3719)) (w:=13988) s599x2_3 s599x3_4
private theorem s599x0_4 : Sum (candidate 599) 1 768 7182 := join (a:=1) (n:=384) (m:=384) (z:=(-3087)) (w:=10269) s599x0_2 s599x2_4
private theorem s599x4_5 : Sum (candidate 599) 769 192 (-6348) := checked (by decide +kernel)
private theorem s599x5_6 : Sum (candidate 599) 961 192 1011 := checked (by decide +kernel)
private theorem s599x4_6 : Sum (candidate 599) 769 384 (-5337) := join (a:=769) (n:=192) (m:=192) (z:=(-6348)) (w:=1011) s599x4_5 s599x5_6
private theorem s599x6_7 : Sum (candidate 599) 1153 192 (-16002) := checked (by decide +kernel)
private theorem s599x7_8 : Sum (candidate 599) 1345 192 1904 := checked (by decide +kernel)
private theorem s599x8_9 : Sum (candidate 599) 1537 165 38011 := checked (by decide +kernel)
private theorem s599x7_9 : Sum (candidate 599) 1345 357 39915 := join (a:=1345) (n:=192) (m:=165) (z:=1904) (w:=38011) s599x7_8 s599x8_9
private theorem s599x6_9 : Sum (candidate 599) 1153 549 23913 := join (a:=1153) (n:=192) (m:=357) (z:=(-16002)) (w:=39915) s599x6_7 s599x7_9
private theorem s599x4_9 : Sum (candidate 599) 769 933 18576 := join (a:=769) (n:=384) (m:=549) (z:=(-5337)) (w:=23913) s599x4_6 s599x6_9
private theorem s599x0_9 : Sum (candidate 599) 1 1701 25758 := join (a:=1) (n:=768) (m:=933) (z:=7182) (w:=18576) s599x0_4 s599x4_9
private theorem p599x0_1 : Sum (page 599) 0 32 1537871 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p599x1_2 : Sum (page 599) 32 32 (-1239308) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p599x2_3 : Sum (page 599) 64 32 (-1583486) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p599x1_3 : Sum (page 599) 32 64 (-2822794) := join (a:=32) (n:=32) (m:=32) (z:=(-1239308)) (w:=(-1583486)) p599x1_2 p599x2_3
private theorem p599x0_3 : Sum (page 599) 0 96 (-1284923) := join (a:=0) (n:=32) (m:=64) (z:=1537871) (w:=(-2822794)) p599x0_1 p599x1_3
private theorem p599x3_4 : Sum (page 599) 96 32 1123219 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p599x4_5 : Sum (page 599) 128 32 166794 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p599x3_5 : Sum (page 599) 96 64 1290013 := join (a:=96) (n:=32) (m:=32) (z:=1123219) (w:=166794) p599x3_4 p599x4_5
private theorem p599x5_6 : Sum (page 599) 160 32 54076 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p599x6_7 : Sum (page 599) 192 32 (-731607) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p599x5_7 : Sum (page 599) 160 64 (-677531) := join (a:=160) (n:=32) (m:=32) (z:=54076) (w:=(-731607)) p599x5_6 p599x6_7
private theorem p599x3_7 : Sum (page 599) 96 128 612482 := join (a:=96) (n:=64) (m:=64) (z:=1290013) (w:=(-677531)) p599x3_5 p599x5_7
private theorem p599x0_7 : Sum (page 599) 0 224 (-672441) := join (a:=0) (n:=96) (m:=128) (z:=(-1284923)) (w:=612482) p599x0_3 p599x3_7
private theorem p599x7_8 : Sum (page 599) 224 32 807540 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p599x8_9 : Sum (page 599) 256 32 655393 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p599x7_9 : Sum (page 599) 224 64 1462933 := join (a:=224) (n:=32) (m:=32) (z:=807540) (w:=655393) p599x7_8 p599x8_9
private theorem p599x9_10 : Sum (page 599) 288 32 (-1163481) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p599x10_11 : Sum (page 599) 320 32 (-375289) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p599x9_11 : Sum (page 599) 288 64 (-1538770) := join (a:=288) (n:=32) (m:=32) (z:=(-1163481)) (w:=(-375289)) p599x9_10 p599x10_11
private theorem p599x7_11 : Sum (page 599) 224 128 (-75837) := join (a:=224) (n:=64) (m:=64) (z:=1462933) (w:=(-1538770)) p599x7_9 p599x9_11
private theorem p599x11_12 : Sum (page 599) 352 32 699353 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p599x12_13 : Sum (page 599) 384 32 534510 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p599x11_13 : Sum (page 599) 352 64 1233863 := join (a:=352) (n:=32) (m:=32) (z:=699353) (w:=534510) p599x11_12 p599x12_13
private theorem p599x13_14 : Sum (page 599) 416 32 (-16560) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p599x14_15 : Sum (page 599) 448 32 (-371734) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p599x13_15 : Sum (page 599) 416 64 (-388294) := join (a:=416) (n:=32) (m:=32) (z:=(-16560)) (w:=(-371734)) p599x13_14 p599x14_15
private theorem p599x11_15 : Sum (page 599) 352 128 845569 := join (a:=352) (n:=64) (m:=64) (z:=1233863) (w:=(-388294)) p599x11_13 p599x13_15
private theorem p599x7_15 : Sum (page 599) 224 256 769732 := join (a:=224) (n:=128) (m:=128) (z:=(-75837)) (w:=845569) p599x7_11 p599x11_15
private theorem p599x0_15 : Sum (page 599) 0 480 97291 := join (a:=0) (n:=224) (m:=256) (z:=(-672441)) (w:=769732) p599x0_7 p599x7_15
private theorem p599x15_16 : Sum (page 599) 480 32 (-473555) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p599x16_17 : Sum (page 599) 512 32 404717 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p599x17_18 : Sum (page 599) 544 32 (-485356) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p599x16_18 : Sum (page 599) 512 64 (-80639) := join (a:=512) (n:=32) (m:=32) (z:=404717) (w:=(-485356)) p599x16_17 p599x17_18
private theorem p599x15_18 : Sum (page 599) 480 96 (-554194) := join (a:=480) (n:=32) (m:=64) (z:=(-473555)) (w:=(-80639)) p599x15_16 p599x16_18
private theorem p599x18_19 : Sum (page 599) 576 32 (-9518) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p599x19_20 : Sum (page 599) 608 32 811145 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p599x18_20 : Sum (page 599) 576 64 801627 := join (a:=576) (n:=32) (m:=32) (z:=(-9518)) (w:=811145) p599x18_19 p599x19_20
private theorem p599x20_21 : Sum (page 599) 640 32 70869 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p599x21_22 : Sum (page 599) 672 32 (-101179) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p599x20_22 : Sum (page 599) 640 64 (-30310) := join (a:=640) (n:=32) (m:=32) (z:=70869) (w:=(-101179)) p599x20_21 p599x21_22
private theorem p599x18_22 : Sum (page 599) 576 128 771317 := join (a:=576) (n:=64) (m:=64) (z:=801627) (w:=(-30310)) p599x18_20 p599x20_22
private theorem p599x15_22 : Sum (page 599) 480 224 217123 := join (a:=480) (n:=96) (m:=128) (z:=(-554194)) (w:=771317) p599x15_18 p599x18_22
private theorem p599x22_23 : Sum (page 599) 704 32 (-54602) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p599x23_24 : Sum (page 599) 736 32 (-166624) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p599x22_24 : Sum (page 599) 704 64 (-221226) := join (a:=704) (n:=32) (m:=32) (z:=(-54602)) (w:=(-166624)) p599x22_23 p599x23_24
private theorem p599x24_25 : Sum (page 599) 768 32 (-236453) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p599x25_26 : Sum (page 599) 800 32 (-169723) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p599x24_26 : Sum (page 599) 768 64 (-406176) := join (a:=768) (n:=32) (m:=32) (z:=(-236453)) (w:=(-169723)) p599x24_25 p599x25_26
private theorem p599x22_26 : Sum (page 599) 704 128 (-627402) := join (a:=704) (n:=64) (m:=64) (z:=(-221226)) (w:=(-406176)) p599x22_24 p599x24_26
private theorem p599x26_27 : Sum (page 599) 832 32 93234 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p599x27_28 : Sum (page 599) 864 32 (-141659) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p599x26_28 : Sum (page 599) 832 64 (-48425) := join (a:=832) (n:=32) (m:=32) (z:=93234) (w:=(-141659)) p599x26_27 p599x27_28
private theorem p599x28_29 : Sum (page 599) 896 32 105742 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p599x29_30 : Sum (page 599) 928 30 417024 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p599x28_30 : Sum (page 599) 896 62 522766 := join (a:=896) (n:=32) (m:=30) (z:=105742) (w:=417024) p599x28_29 p599x29_30
private theorem p599x26_30 : Sum (page 599) 832 126 474341 := join (a:=832) (n:=64) (m:=62) (z:=(-48425)) (w:=522766) p599x26_28 p599x28_30
private theorem p599x22_30 : Sum (page 599) 704 254 (-153061) := join (a:=704) (n:=128) (m:=126) (z:=(-627402)) (w:=474341) p599x22_26 p599x26_30
private theorem p599x15_30 : Sum (page 599) 480 478 64062 := join (a:=480) (n:=224) (m:=254) (z:=217123) (w:=(-153061)) p599x15_22 p599x22_30
private theorem p599x0_30 : Sum (page 599) 0 958 161353 := join (a:=0) (n:=480) (m:=478) (z:=97291) (w:=64062) p599x0_15 p599x15_30
private theorem r599 : Mixed 599 600 := rect_one (certify (K:=1701) (blocks:=958) (s:=25758) (t:=161353) (by decide +kernel) s599x0_9 p599x0_30 (by decide +kernel))
private theorem g599 : Mixed 600 601 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s601x0_1 : Sum (candidate 601) 1 192 (-417) := checked (by decide +kernel)
private theorem s601x1_2 : Sum (candidate 601) 193 192 (-2378) := checked (by decide +kernel)
private theorem s601x0_2 : Sum (candidate 601) 1 384 (-2795) := join (a:=1) (n:=192) (m:=192) (z:=(-417)) (w:=(-2378)) s601x0_1 s601x1_2
private theorem s601x2_3 : Sum (candidate 601) 385 192 (-4441) := checked (by decide +kernel)
private theorem s601x3_4 : Sum (candidate 601) 577 192 13359 := checked (by decide +kernel)
private theorem s601x2_4 : Sum (candidate 601) 385 384 8918 := join (a:=385) (n:=192) (m:=192) (z:=(-4441)) (w:=13359) s601x2_3 s601x3_4
private theorem s601x0_4 : Sum (candidate 601) 1 768 6123 := join (a:=1) (n:=384) (m:=384) (z:=(-2795)) (w:=8918) s601x0_2 s601x2_4
private theorem s601x4_5 : Sum (candidate 601) 769 192 (-4481) := checked (by decide +kernel)
private theorem s601x5_6 : Sum (candidate 601) 961 192 8 := checked (by decide +kernel)
private theorem s601x4_6 : Sum (candidate 601) 769 384 (-4473) := join (a:=769) (n:=192) (m:=192) (z:=(-4481)) (w:=8) s601x4_5 s601x5_6
private theorem s601x6_7 : Sum (candidate 601) 1153 192 (-15659) := checked (by decide +kernel)
private theorem s601x7_8 : Sum (candidate 601) 1345 192 3037 := checked (by decide +kernel)
private theorem s601x8_9 : Sum (candidate 601) 1537 161 36635 := checked (by decide +kernel)
private theorem s601x7_9 : Sum (candidate 601) 1345 353 39672 := join (a:=1345) (n:=192) (m:=161) (z:=3037) (w:=36635) s601x7_8 s601x8_9
private theorem s601x6_9 : Sum (candidate 601) 1153 545 24013 := join (a:=1153) (n:=192) (m:=353) (z:=(-15659)) (w:=39672) s601x6_7 s601x7_9
private theorem s601x4_9 : Sum (candidate 601) 769 929 19540 := join (a:=769) (n:=384) (m:=545) (z:=(-4473)) (w:=24013) s601x4_6 s601x6_9
private theorem s601x0_9 : Sum (candidate 601) 1 1697 25663 := join (a:=1) (n:=768) (m:=929) (z:=6123) (w:=19540) s601x0_4 s601x4_9
private theorem p601x0_1 : Sum (page 601) 0 32 1532823 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p601x1_2 : Sum (page 601) 32 32 (-1235129) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p601x2_3 : Sum (page 601) 64 32 (-1578338) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p601x1_3 : Sum (page 601) 32 64 (-2813467) := join (a:=32) (n:=32) (m:=32) (z:=(-1235129)) (w:=(-1578338)) p601x1_2 p601x2_3
private theorem p601x0_3 : Sum (page 601) 0 96 (-1280644) := join (a:=0) (n:=32) (m:=64) (z:=1532823) (w:=(-2813467)) p601x0_1 p601x1_3
private theorem p601x3_4 : Sum (page 601) 96 32 1119461 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p601x4_5 : Sum (page 601) 128 32 166367 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p601x3_5 : Sum (page 601) 96 64 1285828 := join (a:=96) (n:=32) (m:=32) (z:=1119461) (w:=166367) p601x3_4 p601x4_5
private theorem p601x5_6 : Sum (page 601) 160 32 53944 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p601x6_7 : Sum (page 601) 192 32 (-729127) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p601x5_7 : Sum (page 601) 160 64 (-675183) := join (a:=160) (n:=32) (m:=32) (z:=53944) (w:=(-729127)) p601x5_6 p601x6_7
private theorem p601x3_7 : Sum (page 601) 96 128 610645 := join (a:=96) (n:=64) (m:=64) (z:=1285828) (w:=(-675183)) p601x3_5 p601x5_7
private theorem p601x0_7 : Sum (page 601) 0 224 (-669999) := join (a:=0) (n:=96) (m:=128) (z:=(-1280644)) (w:=610645) p601x0_3 p601x3_7
private theorem p601x7_8 : Sum (page 601) 224 32 804830 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p601x8_9 : Sum (page 601) 256 32 653224 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p601x7_9 : Sum (page 601) 224 64 1458054 := join (a:=224) (n:=32) (m:=32) (z:=804830) (w:=653224) p601x7_8 p601x8_9
private theorem p601x9_10 : Sum (page 601) 288 32 (-1159598) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p601x10_11 : Sum (page 601) 320 32 (-374038) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p601x9_11 : Sum (page 601) 288 64 (-1533636) := join (a:=288) (n:=32) (m:=32) (z:=(-1159598)) (w:=(-374038)) p601x9_10 p601x10_11
private theorem p601x7_11 : Sum (page 601) 224 128 (-75582) := join (a:=224) (n:=64) (m:=64) (z:=1458054) (w:=(-1533636)) p601x7_9 p601x9_11
private theorem p601x11_12 : Sum (page 601) 352 32 696974 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p601x12_13 : Sum (page 601) 384 32 532781 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p601x11_13 : Sum (page 601) 352 64 1229755 := join (a:=352) (n:=32) (m:=32) (z:=696974) (w:=532781) p601x11_12 p601x12_13
private theorem p601x13_14 : Sum (page 601) 416 32 (-16563) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p601x14_15 : Sum (page 601) 448 32 (-370509) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p601x13_15 : Sum (page 601) 416 64 (-387072) := join (a:=416) (n:=32) (m:=32) (z:=(-16563)) (w:=(-370509)) p601x13_14 p601x14_15
private theorem p601x11_15 : Sum (page 601) 352 128 842683 := join (a:=352) (n:=64) (m:=64) (z:=1229755) (w:=(-387072)) p601x11_13 p601x13_15
private theorem p601x7_15 : Sum (page 601) 224 256 767101 := join (a:=224) (n:=128) (m:=128) (z:=(-75582)) (w:=842683) p601x7_11 p601x11_15
private theorem p601x0_15 : Sum (page 601) 0 480 97102 := join (a:=0) (n:=224) (m:=256) (z:=(-669999)) (w:=767101) p601x0_7 p601x7_15
private theorem p601x15_16 : Sum (page 601) 480 32 (-472030) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p601x16_17 : Sum (page 601) 512 32 403369 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p601x17_18 : Sum (page 601) 544 32 (-483852) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p601x16_18 : Sum (page 601) 512 64 (-80483) := join (a:=512) (n:=32) (m:=32) (z:=403369) (w:=(-483852)) p601x16_17 p601x17_18
private theorem p601x15_18 : Sum (page 601) 480 96 (-552513) := join (a:=480) (n:=32) (m:=64) (z:=(-472030)) (w:=(-80483)) p601x15_16 p601x16_18
private theorem p601x18_19 : Sum (page 601) 576 32 (-9550) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p601x19_20 : Sum (page 601) 608 32 808398 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p601x18_20 : Sum (page 601) 576 64 798848 := join (a:=576) (n:=32) (m:=32) (z:=(-9550)) (w:=808398) p601x18_19 p601x19_20
private theorem p601x20_21 : Sum (page 601) 640 32 70681 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p601x21_22 : Sum (page 601) 672 32 (-100780) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p601x20_22 : Sum (page 601) 640 64 (-30099) := join (a:=640) (n:=32) (m:=32) (z:=70681) (w:=(-100780)) p601x20_21 p601x21_22
private theorem p601x18_22 : Sum (page 601) 576 128 768749 := join (a:=576) (n:=64) (m:=64) (z:=798848) (w:=(-30099)) p601x18_20 p601x20_22
private theorem p601x15_22 : Sum (page 601) 480 224 216236 := join (a:=480) (n:=96) (m:=128) (z:=(-552513)) (w:=768749) p601x15_18 p601x18_22
private theorem p601x22_23 : Sum (page 601) 704 32 (-54350) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p601x23_24 : Sum (page 601) 736 32 (-166061) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p601x22_24 : Sum (page 601) 704 64 (-220411) := join (a:=704) (n:=32) (m:=32) (z:=(-54350)) (w:=(-166061)) p601x22_23 p601x23_24
private theorem p601x24_25 : Sum (page 601) 768 32 (-235695) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p601x25_26 : Sum (page 601) 800 32 (-169154) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p601x24_26 : Sum (page 601) 768 64 (-404849) := join (a:=768) (n:=32) (m:=32) (z:=(-235695)) (w:=(-169154)) p601x24_25 p601x25_26
private theorem p601x22_26 : Sum (page 601) 704 128 (-625260) := join (a:=704) (n:=64) (m:=64) (z:=(-220411)) (w:=(-404849)) p601x22_24 p601x24_26
private theorem p601x26_27 : Sum (page 601) 832 32 93079 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p601x27_28 : Sum (page 601) 864 32 (-141216) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p601x26_28 : Sum (page 601) 832 64 (-48137) := join (a:=832) (n:=32) (m:=32) (z:=93079) (w:=(-141216)) p601x26_27 p601x27_28
private theorem p601x28_29 : Sum (page 601) 896 32 105339 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p601x29_30 : Sum (page 601) 928 29 397061 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p601x28_30 : Sum (page 601) 896 61 502400 := join (a:=896) (n:=32) (m:=29) (z:=105339) (w:=397061) p601x28_29 p601x29_30
private theorem p601x26_30 : Sum (page 601) 832 125 454263 := join (a:=832) (n:=64) (m:=61) (z:=(-48137)) (w:=502400) p601x26_28 p601x28_30
private theorem p601x22_30 : Sum (page 601) 704 253 (-170997) := join (a:=704) (n:=128) (m:=125) (z:=(-625260)) (w:=454263) p601x22_26 p601x26_30
private theorem p601x15_30 : Sum (page 601) 480 477 45239 := join (a:=480) (n:=224) (m:=253) (z:=216236) (w:=(-170997)) p601x15_22 p601x22_30
private theorem p601x0_30 : Sum (page 601) 0 957 142341 := join (a:=0) (n:=480) (m:=477) (z:=97102) (w:=45239) p601x0_15 p601x15_30
private theorem r601 : Mixed 601 602 := rect_one (certify (K:=1697) (blocks:=957) (s:=25663) (t:=142341) (by decide +kernel) s601x0_9 p601x0_30 (by decide +kernel))
private theorem g601 : Mixed 602 607 := from_sparse (skip_interval (n:=5) (w:=0x2028101202) (by decide +kernel))
private theorem s607x0_1 : Sum (candidate 607) 1 192 (-421) := checked (by decide +kernel)
private theorem s607x1_2 : Sum (candidate 607) 193 192 (-1201) := checked (by decide +kernel)
private theorem s607x0_2 : Sum (candidate 607) 1 384 (-1622) := join (a:=1) (n:=192) (m:=192) (z:=(-421)) (w:=(-1201)) s607x0_1 s607x1_2
private theorem s607x2_3 : Sum (candidate 607) 385 192 (-6614) := checked (by decide +kernel)
private theorem s607x3_4 : Sum (candidate 607) 577 192 10964 := checked (by decide +kernel)
private theorem s607x2_4 : Sum (candidate 607) 385 384 4350 := join (a:=385) (n:=192) (m:=192) (z:=(-6614)) (w:=10964) s607x2_3 s607x3_4
private theorem s607x0_4 : Sum (candidate 607) 1 768 2728 := join (a:=1) (n:=384) (m:=384) (z:=(-1622)) (w:=4350) s607x0_2 s607x2_4
private theorem s607x4_5 : Sum (candidate 607) 769 192 777 := checked (by decide +kernel)
private theorem s607x5_6 : Sum (candidate 607) 961 192 (-2455) := checked (by decide +kernel)
private theorem s607x4_6 : Sum (candidate 607) 769 384 (-1678) := join (a:=769) (n:=192) (m:=192) (z:=777) (w:=(-2455)) s607x4_5 s607x5_6
private theorem s607x6_7 : Sum (candidate 607) 1153 192 (-15172) := checked (by decide +kernel)
private theorem s607x7_8 : Sum (candidate 607) 1345 192 8277 := checked (by decide +kernel)
private theorem s607x8_9 : Sum (candidate 607) 1537 153 31983 := checked (by decide +kernel)
private theorem s607x7_9 : Sum (candidate 607) 1345 345 40260 := join (a:=1345) (n:=192) (m:=153) (z:=8277) (w:=31983) s607x7_8 s607x8_9
private theorem s607x6_9 : Sum (candidate 607) 1153 537 25088 := join (a:=1153) (n:=192) (m:=345) (z:=(-15172)) (w:=40260) s607x6_7 s607x7_9
private theorem s607x4_9 : Sum (candidate 607) 769 921 23410 := join (a:=769) (n:=384) (m:=537) (z:=(-1678)) (w:=25088) s607x4_6 s607x6_9
private theorem s607x0_9 : Sum (candidate 607) 1 1689 26138 := join (a:=1) (n:=768) (m:=921) (z:=2728) (w:=23410) s607x0_4 s607x4_9
private theorem p607x0_1 : Sum (page 607) 0 32 1517667 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p607x1_2 : Sum (page 607) 32 32 (-1222935) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p607x2_3 : Sum (page 607) 64 32 (-1562728) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p607x1_3 : Sum (page 607) 32 64 (-2785663) := join (a:=32) (n:=32) (m:=32) (z:=(-1222935)) (w:=(-1562728)) p607x1_2 p607x2_3
private theorem p607x0_3 : Sum (page 607) 0 96 (-1267996) := join (a:=0) (n:=32) (m:=64) (z:=1517667) (w:=(-2785663)) p607x0_1 p607x1_3
private theorem p607x3_4 : Sum (page 607) 96 32 1108389 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p607x4_5 : Sum (page 607) 128 32 164702 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p607x3_5 : Sum (page 607) 96 64 1273091 := join (a:=96) (n:=32) (m:=32) (z:=1108389) (w:=164702) p607x3_4 p607x4_5
private theorem p607x5_6 : Sum (page 607) 160 32 53412 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p607x6_7 : Sum (page 607) 192 32 (-721947) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p607x5_7 : Sum (page 607) 160 64 (-668535) := join (a:=160) (n:=32) (m:=32) (z:=53412) (w:=(-721947)) p607x5_6 p607x6_7
private theorem p607x3_7 : Sum (page 607) 96 128 604556 := join (a:=96) (n:=64) (m:=64) (z:=1273091) (w:=(-668535)) p607x3_5 p607x5_7
private theorem p607x0_7 : Sum (page 607) 0 224 (-663440) := join (a:=0) (n:=96) (m:=128) (z:=(-1267996)) (w:=604556) p607x0_3 p607x3_7
private theorem p607x7_8 : Sum (page 607) 224 32 796924 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p607x8_9 : Sum (page 607) 256 32 646778 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p607x7_9 : Sum (page 607) 224 64 1443702 := join (a:=224) (n:=32) (m:=32) (z:=796924) (w:=646778) p607x7_8 p607x8_9
private theorem p607x9_10 : Sum (page 607) 288 32 (-1148115) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p607x10_11 : Sum (page 607) 320 32 (-370374) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p607x9_11 : Sum (page 607) 288 64 (-1518489) := join (a:=288) (n:=32) (m:=32) (z:=(-1148115)) (w:=(-370374)) p607x9_10 p607x10_11
private theorem p607x7_11 : Sum (page 607) 224 128 (-74787) := join (a:=224) (n:=64) (m:=64) (z:=1443702) (w:=(-1518489)) p607x7_9 p607x9_11
private theorem p607x11_12 : Sum (page 607) 352 32 690081 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p607x12_13 : Sum (page 607) 384 32 527491 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p607x11_13 : Sum (page 607) 352 64 1217572 := join (a:=352) (n:=32) (m:=32) (z:=690081) (w:=527491) p607x11_12 p607x12_13
private theorem p607x13_14 : Sum (page 607) 416 32 (-16389) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p607x14_15 : Sum (page 607) 448 32 (-366922) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p607x13_15 : Sum (page 607) 416 64 (-383311) := join (a:=416) (n:=32) (m:=32) (z:=(-16389)) (w:=(-366922)) p607x13_14 p607x14_15
private theorem p607x11_15 : Sum (page 607) 352 128 834261 := join (a:=352) (n:=64) (m:=64) (z:=1217572) (w:=(-383311)) p607x11_13 p607x13_15
private theorem p607x7_15 : Sum (page 607) 224 256 759474 := join (a:=224) (n:=128) (m:=128) (z:=(-74787)) (w:=834261) p607x7_11 p607x11_15
private theorem p607x0_15 : Sum (page 607) 0 480 96034 := join (a:=0) (n:=224) (m:=256) (z:=(-663440)) (w:=759474) p607x0_7 p607x7_15
private theorem p607x15_16 : Sum (page 607) 480 32 (-467327) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p607x16_17 : Sum (page 607) 512 32 399464 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p607x17_18 : Sum (page 607) 544 32 (-478962) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p607x16_18 : Sum (page 607) 512 64 (-79498) := join (a:=512) (n:=32) (m:=32) (z:=399464) (w:=(-478962)) p607x16_17 p607x17_18
private theorem p607x15_18 : Sum (page 607) 480 96 (-546825) := join (a:=480) (n:=32) (m:=64) (z:=(-467327)) (w:=(-79498)) p607x15_16 p607x16_18
private theorem p607x18_19 : Sum (page 607) 576 32 (-9465) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p607x19_20 : Sum (page 607) 608 32 800395 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p607x18_20 : Sum (page 607) 576 64 790930 := join (a:=576) (n:=32) (m:=32) (z:=(-9465)) (w:=800395) p607x18_19 p607x19_20
private theorem p607x20_21 : Sum (page 607) 640 32 69885 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p607x21_22 : Sum (page 607) 672 32 (-99878) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p607x20_22 : Sum (page 607) 640 64 (-29993) := join (a:=640) (n:=32) (m:=32) (z:=69885) (w:=(-99878)) p607x20_21 p607x21_22
private theorem p607x18_22 : Sum (page 607) 576 128 760937 := join (a:=576) (n:=64) (m:=64) (z:=790930) (w:=(-29993)) p607x18_20 p607x20_22
private theorem p607x15_22 : Sum (page 607) 480 224 214112 := join (a:=480) (n:=96) (m:=128) (z:=(-546825)) (w:=760937) p607x15_18 p607x18_22
private theorem p607x22_23 : Sum (page 607) 704 32 (-53896) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p607x23_24 : Sum (page 607) 736 32 (-164372) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p607x22_24 : Sum (page 607) 704 64 (-218268) := join (a:=704) (n:=32) (m:=32) (z:=(-53896)) (w:=(-164372)) p607x22_23 p607x23_24
private theorem p607x24_25 : Sum (page 607) 768 32 (-233278) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p607x25_26 : Sum (page 607) 800 32 (-167437) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p607x24_26 : Sum (page 607) 768 64 (-400715) := join (a:=768) (n:=32) (m:=32) (z:=(-233278)) (w:=(-167437)) p607x24_25 p607x25_26
private theorem p607x22_26 : Sum (page 607) 704 128 (-618983) := join (a:=704) (n:=64) (m:=64) (z:=(-218268)) (w:=(-400715)) p607x22_24 p607x24_26
private theorem p607x26_27 : Sum (page 607) 832 32 92070 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p607x27_28 : Sum (page 607) 864 32 (-139819) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p607x26_28 : Sum (page 607) 832 64 (-47749) := join (a:=832) (n:=32) (m:=32) (z:=92070) (w:=(-139819)) p607x26_27 p607x27_28
private theorem p607x28_29 : Sum (page 607) 896 32 104293 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p607x29_30 : Sum (page 607) 928 24 271759 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p607x28_30 : Sum (page 607) 896 56 376052 := join (a:=896) (n:=32) (m:=24) (z:=104293) (w:=271759) p607x28_29 p607x29_30
private theorem p607x26_30 : Sum (page 607) 832 120 328303 := join (a:=832) (n:=64) (m:=56) (z:=(-47749)) (w:=376052) p607x26_28 p607x28_30
private theorem p607x22_30 : Sum (page 607) 704 248 (-290680) := join (a:=704) (n:=128) (m:=120) (z:=(-618983)) (w:=328303) p607x22_26 p607x26_30
private theorem p607x15_30 : Sum (page 607) 480 472 (-76568) := join (a:=480) (n:=224) (m:=248) (z:=214112) (w:=(-290680)) p607x15_22 p607x22_30
private theorem p607x0_30 : Sum (page 607) 0 952 19466 := join (a:=0) (n:=480) (m:=472) (z:=96034) (w:=(-76568)) p607x0_15 p607x15_30
private theorem r607 : Mixed 607 608 := rect_one (certify (K:=1689) (blocks:=952) (s:=26138) (t:=19466) (by decide +kernel) s607x0_9 p607x0_30 (by decide +kernel))
private theorem g607 : Mixed 608 613 := from_sparse (skip_interval (n:=5) (w:=0x4068080613) (by decide +kernel))
private theorem s613x0_1 : Sum (candidate 613) 1 192 (-376) := checked (by decide +kernel)
private theorem s613x1_2 : Sum (candidate 613) 193 192 140 := checked (by decide +kernel)
private theorem s613x0_2 : Sum (candidate 613) 1 384 (-236) := join (a:=1) (n:=192) (m:=192) (z:=(-376)) (w:=140) s613x0_1 s613x1_2
private theorem s613x2_3 : Sum (candidate 613) 385 192 (-8654) := checked (by decide +kernel)
private theorem s613x3_4 : Sum (candidate 613) 577 192 8843 := checked (by decide +kernel)
private theorem s613x2_4 : Sum (candidate 613) 385 384 189 := join (a:=385) (n:=192) (m:=192) (z:=(-8654)) (w:=8843) s613x2_3 s613x3_4
private theorem s613x0_4 : Sum (candidate 613) 1 768 (-47) := join (a:=1) (n:=384) (m:=384) (z:=(-236)) (w:=189) s613x0_2 s613x2_4
private theorem s613x4_5 : Sum (candidate 613) 769 192 4734 := checked (by decide +kernel)
private theorem s613x5_6 : Sum (candidate 613) 961 192 (-2888) := checked (by decide +kernel)
private theorem s613x4_6 : Sum (candidate 613) 769 384 1846 := join (a:=769) (n:=192) (m:=192) (z:=4734) (w:=(-2888)) s613x4_5 s613x5_6
private theorem s613x6_7 : Sum (candidate 613) 1153 192 (-16524) := checked (by decide +kernel)
private theorem s613x7_8 : Sum (candidate 613) 1345 192 15057 := checked (by decide +kernel)
private theorem s613x8_9 : Sum (candidate 613) 1537 146 25860 := checked (by decide +kernel)
private theorem s613x7_9 : Sum (candidate 613) 1345 338 40917 := join (a:=1345) (n:=192) (m:=146) (z:=15057) (w:=25860) s613x7_8 s613x8_9
private theorem s613x6_9 : Sum (candidate 613) 1153 530 24393 := join (a:=1153) (n:=192) (m:=338) (z:=(-16524)) (w:=40917) s613x6_7 s613x7_9
private theorem s613x4_9 : Sum (candidate 613) 769 914 26239 := join (a:=769) (n:=384) (m:=530) (z:=1846) (w:=24393) s613x4_6 s613x6_9
private theorem s613x0_9 : Sum (candidate 613) 1 1682 26192 := join (a:=1) (n:=768) (m:=914) (z:=(-47)) (w:=26239) s613x0_4 s613x4_9
private theorem p613x0_1 : Sum (page 613) 0 32 1502821 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p613x1_2 : Sum (page 613) 32 32 (-1211042) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p613x2_3 : Sum (page 613) 64 32 (-1547393) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p613x1_3 : Sum (page 613) 32 64 (-2758435) := join (a:=32) (n:=32) (m:=32) (z:=(-1211042)) (w:=(-1547393)) p613x1_2 p613x2_3
private theorem p613x0_3 : Sum (page 613) 0 96 (-1255614) := join (a:=0) (n:=32) (m:=64) (z:=1502821) (w:=(-2758435)) p613x0_1 p613x1_3
private theorem p613x3_4 : Sum (page 613) 96 32 1097538 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p613x4_5 : Sum (page 613) 128 32 163078 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p613x3_5 : Sum (page 613) 96 64 1260616 := join (a:=96) (n:=32) (m:=32) (z:=1097538) (w:=163078) p613x3_4 p613x4_5
private theorem p613x5_6 : Sum (page 613) 160 32 52833 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p613x6_7 : Sum (page 613) 192 32 (-714926) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p613x5_7 : Sum (page 613) 160 64 (-662093) := join (a:=160) (n:=32) (m:=32) (z:=52833) (w:=(-714926)) p613x5_6 p613x6_7
private theorem p613x3_7 : Sum (page 613) 96 128 598523 := join (a:=96) (n:=64) (m:=64) (z:=1260616) (w:=(-662093)) p613x3_5 p613x5_7
private theorem p613x0_7 : Sum (page 613) 0 224 (-657091) := join (a:=0) (n:=96) (m:=128) (z:=(-1255614)) (w:=598523) p613x0_3 p613x3_7
private theorem p613x7_8 : Sum (page 613) 224 32 789095 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p613x8_9 : Sum (page 613) 256 32 640470 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p613x7_9 : Sum (page 613) 224 64 1429565 := join (a:=224) (n:=32) (m:=32) (z:=789095) (w:=640470) p613x7_8 p613x8_9
private theorem p613x9_10 : Sum (page 613) 288 32 (-1136912) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p613x10_11 : Sum (page 613) 320 32 (-366715) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p613x9_11 : Sum (page 613) 288 64 (-1503627) := join (a:=288) (n:=32) (m:=32) (z:=(-1136912)) (w:=(-366715)) p613x9_10 p613x10_11
private theorem p613x7_11 : Sum (page 613) 224 128 (-74062) := join (a:=224) (n:=64) (m:=64) (z:=1429565) (w:=(-1503627)) p613x7_9 p613x9_11
private theorem p613x11_12 : Sum (page 613) 352 32 683241 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p613x12_13 : Sum (page 613) 384 32 522391 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p613x11_13 : Sum (page 613) 352 64 1205632 := join (a:=352) (n:=32) (m:=32) (z:=683241) (w:=522391) p613x11_12 p613x12_13
private theorem p613x13_14 : Sum (page 613) 416 32 (-16243) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p613x14_15 : Sum (page 613) 448 32 (-363309) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p613x13_15 : Sum (page 613) 416 64 (-379552) := join (a:=416) (n:=32) (m:=32) (z:=(-16243)) (w:=(-363309)) p613x13_14 p613x14_15
private theorem p613x11_15 : Sum (page 613) 352 128 826080 := join (a:=352) (n:=64) (m:=64) (z:=1205632) (w:=(-379552)) p613x11_13 p613x13_15
private theorem p613x7_15 : Sum (page 613) 224 256 752018 := join (a:=224) (n:=128) (m:=128) (z:=(-74062)) (w:=826080) p613x7_11 p613x11_15
private theorem p613x0_15 : Sum (page 613) 0 480 94927 := join (a:=0) (n:=224) (m:=256) (z:=(-657091)) (w:=752018) p613x0_7 p613x7_15
private theorem p613x15_16 : Sum (page 613) 480 32 (-462788) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p613x16_17 : Sum (page 613) 512 32 395514 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p613x17_18 : Sum (page 613) 544 32 (-474264) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p613x16_18 : Sum (page 613) 512 64 (-78750) := join (a:=512) (n:=32) (m:=32) (z:=395514) (w:=(-474264)) p613x16_17 p613x17_18
private theorem p613x15_18 : Sum (page 613) 480 96 (-541538) := join (a:=480) (n:=32) (m:=64) (z:=(-462788)) (w:=(-78750)) p613x15_16 p613x16_18
private theorem p613x18_19 : Sum (page 613) 576 32 (-9327) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p613x19_20 : Sum (page 613) 608 32 792582 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p613x18_20 : Sum (page 613) 576 64 783255 := join (a:=576) (n:=32) (m:=32) (z:=(-9327)) (w:=792582) p613x18_19 p613x19_20
private theorem p613x20_21 : Sum (page 613) 640 32 69267 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p613x21_22 : Sum (page 613) 672 32 (-98889) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p613x20_22 : Sum (page 613) 640 64 (-29622) := join (a:=640) (n:=32) (m:=32) (z:=69267) (w:=(-98889)) p613x20_21 p613x21_22
private theorem p613x18_22 : Sum (page 613) 576 128 753633 := join (a:=576) (n:=64) (m:=64) (z:=783255) (w:=(-29622)) p613x18_20 p613x20_22
private theorem p613x15_22 : Sum (page 613) 480 224 212095 := join (a:=480) (n:=96) (m:=128) (z:=(-541538)) (w:=753633) p613x15_18 p613x18_22
private theorem p613x22_23 : Sum (page 613) 704 32 (-53371) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p613x23_24 : Sum (page 613) 736 32 (-162814) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p613x22_24 : Sum (page 613) 704 64 (-216185) := join (a:=704) (n:=32) (m:=32) (z:=(-53371)) (w:=(-162814)) p613x22_23 p613x23_24
private theorem p613x24_25 : Sum (page 613) 768 32 (-231044) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p613x25_26 : Sum (page 613) 800 32 (-165815) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p613x24_26 : Sum (page 613) 768 64 (-396859) := join (a:=768) (n:=32) (m:=32) (z:=(-231044)) (w:=(-165815)) p613x24_25 p613x25_26
private theorem p613x22_26 : Sum (page 613) 704 128 (-613044) := join (a:=704) (n:=64) (m:=64) (z:=(-216185)) (w:=(-396859)) p613x22_24 p613x24_26
private theorem p613x26_27 : Sum (page 613) 832 32 91153 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p613x27_28 : Sum (page 613) 864 32 (-138499) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p613x26_28 : Sum (page 613) 832 64 (-47346) := join (a:=832) (n:=32) (m:=32) (z:=91153) (w:=(-138499)) p613x26_27 p613x27_28
private theorem p613x28_29 : Sum (page 613) 896 32 103268 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p613x29_30 : Sum (page 613) 928 19 314737 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p613x28_30 : Sum (page 613) 896 51 418005 := join (a:=896) (n:=32) (m:=19) (z:=103268) (w:=314737) p613x28_29 p613x29_30
private theorem p613x26_30 : Sum (page 613) 832 115 370659 := join (a:=832) (n:=64) (m:=51) (z:=(-47346)) (w:=418005) p613x26_28 p613x28_30
private theorem p613x22_30 : Sum (page 613) 704 243 (-242385) := join (a:=704) (n:=128) (m:=115) (z:=(-613044)) (w:=370659) p613x22_26 p613x26_30
private theorem p613x15_30 : Sum (page 613) 480 467 (-30290) := join (a:=480) (n:=224) (m:=243) (z:=212095) (w:=(-242385)) p613x15_22 p613x22_30
private theorem p613x0_30 : Sum (page 613) 0 947 64637 := join (a:=0) (n:=480) (m:=467) (z:=94927) (w:=(-30290)) p613x0_15 p613x15_30
private theorem r613 : Mixed 613 614 := rect_one (certify (K:=1682) (blocks:=947) (s:=26192) (t:=64637) (by decide +kernel) s613x0_9 p613x0_30 (by decide +kernel))
private theorem g613 : Mixed 614 617 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s617x0_1 : Sum (candidate 617) 1 192 577 := checked (by decide +kernel)
private theorem s617x1_2 : Sum (candidate 617) 193 192 (-113) := checked (by decide +kernel)
private theorem s617x0_2 : Sum (candidate 617) 1 384 464 := join (a:=1) (n:=192) (m:=192) (z:=577) (w:=(-113)) s617x0_1 s617x1_2
private theorem s617x2_3 : Sum (candidate 617) 385 192 (-9378) := checked (by decide +kernel)
private theorem s617x3_4 : Sum (candidate 617) 577 192 6722 := checked (by decide +kernel)
private theorem s617x2_4 : Sum (candidate 617) 385 384 (-2656) := join (a:=385) (n:=192) (m:=192) (z:=(-9378)) (w:=6722) s617x2_3 s617x3_4
private theorem s617x0_4 : Sum (candidate 617) 1 768 (-2192) := join (a:=1) (n:=384) (m:=384) (z:=464) (w:=(-2656)) s617x0_2 s617x2_4
private theorem s617x4_5 : Sum (candidate 617) 769 192 8102 := checked (by decide +kernel)
private theorem s617x5_6 : Sum (candidate 617) 961 192 (-5276) := checked (by decide +kernel)
private theorem s617x4_6 : Sum (candidate 617) 769 384 2826 := join (a:=769) (n:=192) (m:=192) (z:=8102) (w:=(-5276)) s617x4_5 s617x5_6
private theorem s617x6_7 : Sum (candidate 617) 1153 192 (-15627) := checked (by decide +kernel)
private theorem s617x7_8 : Sum (candidate 617) 1345 192 18891 := checked (by decide +kernel)
private theorem s617x8_9 : Sum (candidate 617) 1537 140 22410 := checked (by decide +kernel)
private theorem s617x7_9 : Sum (candidate 617) 1345 332 41301 := join (a:=1345) (n:=192) (m:=140) (z:=18891) (w:=22410) s617x7_8 s617x8_9
private theorem s617x6_9 : Sum (candidate 617) 1153 524 25674 := join (a:=1153) (n:=192) (m:=332) (z:=(-15627)) (w:=41301) s617x6_7 s617x7_9
private theorem s617x4_9 : Sum (candidate 617) 769 908 28500 := join (a:=769) (n:=384) (m:=524) (z:=2826) (w:=25674) s617x4_6 s617x6_9
private theorem s617x0_9 : Sum (candidate 617) 1 1676 26308 := join (a:=1) (n:=768) (m:=908) (z:=(-2192)) (w:=28500) s617x0_4 s617x4_9
private theorem p617x0_1 : Sum (page 617) 0 32 1493079 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p617x1_2 : Sum (page 617) 32 32 (-1203085) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p617x2_3 : Sum (page 617) 64 32 (-1537393) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p617x1_3 : Sum (page 617) 32 64 (-2740478) := join (a:=32) (n:=32) (m:=32) (z:=(-1203085)) (w:=(-1537393)) p617x1_2 p617x2_3
private theorem p617x0_3 : Sum (page 617) 0 96 (-1247399) := join (a:=0) (n:=32) (m:=64) (z:=1493079) (w:=(-2740478)) p617x0_1 p617x1_3
private theorem p617x3_4 : Sum (page 617) 96 32 1090413 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p617x4_5 : Sum (page 617) 128 32 162005 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p617x3_5 : Sum (page 617) 96 64 1252418 := join (a:=96) (n:=32) (m:=32) (z:=1090413) (w:=162005) p617x3_4 p617x4_5
private theorem p617x5_6 : Sum (page 617) 160 32 52438 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p617x6_7 : Sum (page 617) 192 32 (-710268) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p617x5_7 : Sum (page 617) 160 64 (-657830) := join (a:=160) (n:=32) (m:=32) (z:=52438) (w:=(-710268)) p617x5_6 p617x6_7
private theorem p617x3_7 : Sum (page 617) 96 128 594588 := join (a:=96) (n:=64) (m:=64) (z:=1252418) (w:=(-657830)) p617x3_5 p617x5_7
private theorem p617x0_7 : Sum (page 617) 0 224 (-652811) := join (a:=0) (n:=96) (m:=128) (z:=(-1247399)) (w:=594588) p617x0_3 p617x3_7
private theorem p617x7_8 : Sum (page 617) 224 32 784000 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p617x8_9 : Sum (page 617) 256 32 636298 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p617x7_9 : Sum (page 617) 224 64 1420298 := join (a:=224) (n:=32) (m:=32) (z:=784000) (w:=636298) p617x7_8 p617x8_9
private theorem p617x9_10 : Sum (page 617) 288 32 (-1129552) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p617x10_11 : Sum (page 617) 320 32 (-364282) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p617x9_11 : Sum (page 617) 288 64 (-1493834) := join (a:=288) (n:=32) (m:=32) (z:=(-1129552)) (w:=(-364282)) p617x9_10 p617x10_11
private theorem p617x7_11 : Sum (page 617) 224 128 (-73536) := join (a:=224) (n:=64) (m:=64) (z:=1420298) (w:=(-1493834)) p617x7_9 p617x9_11
private theorem p617x11_12 : Sum (page 617) 352 32 678897 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p617x12_13 : Sum (page 617) 384 32 518976 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p617x11_13 : Sum (page 617) 352 64 1197873 := join (a:=352) (n:=32) (m:=32) (z:=678897) (w:=518976) p617x11_12 p617x12_13
private theorem p617x13_14 : Sum (page 617) 416 32 (-16184) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p617x14_15 : Sum (page 617) 448 32 (-360931) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p617x13_15 : Sum (page 617) 416 64 (-377115) := join (a:=416) (n:=32) (m:=32) (z:=(-16184)) (w:=(-360931)) p617x13_14 p617x14_15
private theorem p617x11_15 : Sum (page 617) 352 128 820758 := join (a:=352) (n:=64) (m:=64) (z:=1197873) (w:=(-377115)) p617x11_13 p617x13_15
private theorem p617x7_15 : Sum (page 617) 224 256 747222 := join (a:=224) (n:=128) (m:=128) (z:=(-73536)) (w:=820758) p617x7_11 p617x11_15
private theorem p617x0_15 : Sum (page 617) 0 480 94411 := join (a:=0) (n:=224) (m:=256) (z:=(-652811)) (w:=747222) p617x0_7 p617x7_15
private theorem p617x15_16 : Sum (page 617) 480 32 (-459770) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p617x16_17 : Sum (page 617) 512 32 392942 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p617x17_18 : Sum (page 617) 544 32 (-471222) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p617x16_18 : Sum (page 617) 512 64 (-78280) := join (a:=512) (n:=32) (m:=32) (z:=392942) (w:=(-471222)) p617x16_17 p617x17_18
private theorem p617x15_18 : Sum (page 617) 480 96 (-538050) := join (a:=480) (n:=32) (m:=64) (z:=(-459770)) (w:=(-78280)) p617x15_16 p617x16_18
private theorem p617x18_19 : Sum (page 617) 576 32 (-9323) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p617x19_20 : Sum (page 617) 608 32 787441 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p617x18_20 : Sum (page 617) 576 64 778118 := join (a:=576) (n:=32) (m:=32) (z:=(-9323)) (w:=787441) p617x18_19 p617x19_20
private theorem p617x20_21 : Sum (page 617) 640 32 68778 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p617x21_22 : Sum (page 617) 672 32 (-98296) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p617x20_22 : Sum (page 617) 640 64 (-29518) := join (a:=640) (n:=32) (m:=32) (z:=68778) (w:=(-98296)) p617x20_21 p617x21_22
private theorem p617x18_22 : Sum (page 617) 576 128 748600 := join (a:=576) (n:=64) (m:=64) (z:=778118) (w:=(-29518)) p617x18_20 p617x20_22
private theorem p617x15_22 : Sum (page 617) 480 224 210550 := join (a:=480) (n:=96) (m:=128) (z:=(-538050)) (w:=748600) p617x15_18 p617x18_22
private theorem p617x22_23 : Sum (page 617) 704 32 (-53010) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p617x23_24 : Sum (page 617) 736 32 (-161731) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p617x22_24 : Sum (page 617) 704 64 (-214741) := join (a:=704) (n:=32) (m:=32) (z:=(-53010)) (w:=(-161731)) p617x22_23 p617x23_24
private theorem p617x24_25 : Sum (page 617) 768 32 (-229535) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p617x25_26 : Sum (page 617) 800 32 (-164711) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p617x24_26 : Sum (page 617) 768 64 (-394246) := join (a:=768) (n:=32) (m:=32) (z:=(-229535)) (w:=(-164711)) p617x24_25 p617x25_26
private theorem p617x22_26 : Sum (page 617) 704 128 (-608987) := join (a:=704) (n:=64) (m:=64) (z:=(-214741)) (w:=(-394246)) p617x22_24 p617x24_26
private theorem p617x26_27 : Sum (page 617) 832 32 90635 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p617x27_28 : Sum (page 617) 864 32 (-137552) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p617x26_28 : Sum (page 617) 832 64 (-46917) := join (a:=832) (n:=32) (m:=32) (z:=90635) (w:=(-137552)) p617x26_27 p617x27_28
private theorem p617x28_29 : Sum (page 617) 896 32 102526 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p617x29_30 : Sum (page 617) 928 16 275742 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p617x28_30 : Sum (page 617) 896 48 378268 := join (a:=896) (n:=32) (m:=16) (z:=102526) (w:=275742) p617x28_29 p617x29_30
private theorem p617x26_30 : Sum (page 617) 832 112 331351 := join (a:=832) (n:=64) (m:=48) (z:=(-46917)) (w:=378268) p617x26_28 p617x28_30
private theorem p617x22_30 : Sum (page 617) 704 240 (-277636) := join (a:=704) (n:=128) (m:=112) (z:=(-608987)) (w:=331351) p617x22_26 p617x26_30
private theorem p617x15_30 : Sum (page 617) 480 464 (-67086) := join (a:=480) (n:=224) (m:=240) (z:=210550) (w:=(-277636)) p617x15_22 p617x22_30
private theorem p617x0_30 : Sum (page 617) 0 944 27325 := join (a:=0) (n:=480) (m:=464) (z:=94411) (w:=(-67086)) p617x0_15 p617x15_30
private theorem r617 : Mixed 617 618 := rect_one (certify (K:=1676) (blocks:=944) (s:=26308) (t:=27325) (by decide +kernel) s617x0_9 p617x0_30 (by decide +kernel))
private theorem g617 : Mixed 618 619 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s619x0_1 : Sum (candidate 619) 1 192 254 := checked (by decide +kernel)
private theorem s619x1_2 : Sum (candidate 619) 193 192 436 := checked (by decide +kernel)
private theorem s619x0_2 : Sum (candidate 619) 1 384 690 := join (a:=1) (n:=192) (m:=192) (z:=254) (w:=436) s619x0_1 s619x1_2
private theorem s619x2_3 : Sum (candidate 619) 385 192 (-9700) := checked (by decide +kernel)
private theorem s619x3_4 : Sum (candidate 619) 577 192 5196 := checked (by decide +kernel)
private theorem s619x2_4 : Sum (candidate 619) 385 384 (-4504) := join (a:=385) (n:=192) (m:=192) (z:=(-9700)) (w:=5196) s619x2_3 s619x3_4
private theorem s619x0_4 : Sum (candidate 619) 1 768 (-3814) := join (a:=1) (n:=384) (m:=384) (z:=690) (w:=(-4504)) s619x0_2 s619x2_4
private theorem s619x4_5 : Sum (candidate 619) 769 192 9715 := checked (by decide +kernel)
private theorem s619x5_6 : Sum (candidate 619) 961 192 (-6190) := checked (by decide +kernel)
private theorem s619x4_6 : Sum (candidate 619) 769 384 3525 := join (a:=769) (n:=192) (m:=192) (z:=9715) (w:=(-6190)) s619x4_5 s619x5_6
private theorem s619x6_7 : Sum (candidate 619) 1153 192 (-15198) := checked (by decide +kernel)
private theorem s619x7_8 : Sum (candidate 619) 1345 192 20836 := checked (by decide +kernel)
private theorem s619x8_9 : Sum (candidate 619) 1537 137 20736 := checked (by decide +kernel)
private theorem s619x7_9 : Sum (candidate 619) 1345 329 41572 := join (a:=1345) (n:=192) (m:=137) (z:=20836) (w:=20736) s619x7_8 s619x8_9
private theorem s619x6_9 : Sum (candidate 619) 1153 521 26374 := join (a:=1153) (n:=192) (m:=329) (z:=(-15198)) (w:=41572) s619x6_7 s619x7_9
private theorem s619x4_9 : Sum (candidate 619) 769 905 29899 := join (a:=769) (n:=384) (m:=521) (z:=3525) (w:=26374) s619x4_6 s619x6_9
private theorem s619x0_9 : Sum (candidate 619) 1 1673 26085 := join (a:=1) (n:=768) (m:=905) (z:=(-3814)) (w:=29899) s619x0_4 s619x4_9
private theorem p619x0_1 : Sum (page 619) 0 32 1488238 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p619x1_2 : Sum (page 619) 32 32 (-1199242) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p619x2_3 : Sum (page 619) 64 32 (-1532490) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p619x1_3 : Sum (page 619) 32 64 (-2731732) := join (a:=32) (n:=32) (m:=32) (z:=(-1199242)) (w:=(-1532490)) p619x1_2 p619x2_3
private theorem p619x0_3 : Sum (page 619) 0 96 (-1243494) := join (a:=0) (n:=32) (m:=64) (z:=1488238) (w:=(-2731732)) p619x0_1 p619x1_3
private theorem p619x3_4 : Sum (page 619) 96 32 1086867 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p619x4_5 : Sum (page 619) 128 32 161502 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p619x3_5 : Sum (page 619) 96 64 1248369 := join (a:=96) (n:=32) (m:=32) (z:=1086867) (w:=161502) p619x3_4 p619x4_5
private theorem p619x5_6 : Sum (page 619) 160 32 52349 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p619x6_7 : Sum (page 619) 192 32 (-707968) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p619x5_7 : Sum (page 619) 160 64 (-655619) := join (a:=160) (n:=32) (m:=32) (z:=52349) (w:=(-707968)) p619x5_6 p619x6_7
private theorem p619x3_7 : Sum (page 619) 96 128 592750 := join (a:=96) (n:=64) (m:=64) (z:=1248369) (w:=(-655619)) p619x3_5 p619x5_7
private theorem p619x0_7 : Sum (page 619) 0 224 (-650744) := join (a:=0) (n:=96) (m:=128) (z:=(-1243494)) (w:=592750) p619x0_3 p619x3_7
private theorem p619x7_8 : Sum (page 619) 224 32 781450 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p619x8_9 : Sum (page 619) 256 32 634214 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p619x7_9 : Sum (page 619) 224 64 1415664 := join (a:=224) (n:=32) (m:=32) (z:=781450) (w:=634214) p619x7_8 p619x8_9
private theorem p619x9_10 : Sum (page 619) 288 32 (-1125866) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p619x10_11 : Sum (page 619) 320 32 (-363141) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p619x9_11 : Sum (page 619) 288 64 (-1489007) := join (a:=288) (n:=32) (m:=32) (z:=(-1125866)) (w:=(-363141)) p619x9_10 p619x10_11
private theorem p619x7_11 : Sum (page 619) 224 128 (-73343) := join (a:=224) (n:=64) (m:=64) (z:=1415664) (w:=(-1489007)) p619x7_9 p619x9_11
private theorem p619x11_12 : Sum (page 619) 352 32 676641 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p619x12_13 : Sum (page 619) 384 32 517317 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p619x11_13 : Sum (page 619) 352 64 1193958 := join (a:=352) (n:=32) (m:=32) (z:=676641) (w:=517317) p619x11_12 p619x12_13
private theorem p619x13_14 : Sum (page 619) 416 32 (-16113) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p619x14_15 : Sum (page 619) 448 32 (-359694) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p619x13_15 : Sum (page 619) 416 64 (-375807) := join (a:=416) (n:=32) (m:=32) (z:=(-16113)) (w:=(-359694)) p619x13_14 p619x14_15
private theorem p619x11_15 : Sum (page 619) 352 128 818151 := join (a:=352) (n:=64) (m:=64) (z:=1193958) (w:=(-375807)) p619x11_13 p619x13_15
private theorem p619x7_15 : Sum (page 619) 224 256 744808 := join (a:=224) (n:=128) (m:=128) (z:=(-73343)) (w:=818151) p619x7_11 p619x11_15
private theorem p619x0_15 : Sum (page 619) 0 480 94064 := join (a:=0) (n:=224) (m:=256) (z:=(-650744)) (w:=744808) p619x0_7 p619x7_15
private theorem p619x15_16 : Sum (page 619) 480 32 (-458196) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p619x16_17 : Sum (page 619) 512 32 391676 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p619x17_18 : Sum (page 619) 544 32 (-469692) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p619x16_18 : Sum (page 619) 512 64 (-78016) := join (a:=512) (n:=32) (m:=32) (z:=391676) (w:=(-469692)) p619x16_17 p619x17_18
private theorem p619x15_18 : Sum (page 619) 480 96 (-536212) := join (a:=480) (n:=32) (m:=64) (z:=(-458196)) (w:=(-78016)) p619x15_16 p619x16_18
private theorem p619x18_19 : Sum (page 619) 576 32 (-9255) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p619x19_20 : Sum (page 619) 608 32 784897 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p619x18_20 : Sum (page 619) 576 64 775642 := join (a:=576) (n:=32) (m:=32) (z:=(-9255)) (w:=784897) p619x18_19 p619x19_20
private theorem p619x20_21 : Sum (page 619) 640 32 68499 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p619x21_22 : Sum (page 619) 672 32 (-97865) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p619x20_22 : Sum (page 619) 640 64 (-29366) := join (a:=640) (n:=32) (m:=32) (z:=68499) (w:=(-97865)) p619x20_21 p619x21_22
private theorem p619x18_22 : Sum (page 619) 576 128 746276 := join (a:=576) (n:=64) (m:=64) (z:=775642) (w:=(-29366)) p619x18_20 p619x20_22
private theorem p619x15_22 : Sum (page 619) 480 224 210064 := join (a:=480) (n:=96) (m:=128) (z:=(-536212)) (w:=746276) p619x15_18 p619x18_22
private theorem p619x22_23 : Sum (page 619) 704 32 (-52890) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p619x23_24 : Sum (page 619) 736 32 (-161226) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p619x22_24 : Sum (page 619) 704 64 (-214116) := join (a:=704) (n:=32) (m:=32) (z:=(-52890)) (w:=(-161226)) p619x22_23 p619x23_24
private theorem p619x24_25 : Sum (page 619) 768 32 (-228776) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p619x25_26 : Sum (page 619) 800 32 (-164158) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p619x24_26 : Sum (page 619) 768 64 (-392934) := join (a:=768) (n:=32) (m:=32) (z:=(-228776)) (w:=(-164158)) p619x24_25 p619x25_26
private theorem p619x22_26 : Sum (page 619) 704 128 (-607050) := join (a:=704) (n:=64) (m:=64) (z:=(-214116)) (w:=(-392934)) p619x22_24 p619x24_26
private theorem p619x26_27 : Sum (page 619) 832 32 90361 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p619x27_28 : Sum (page 619) 864 32 (-137116) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p619x26_28 : Sum (page 619) 832 64 (-46755) := join (a:=832) (n:=32) (m:=32) (z:=90361) (w:=(-137116)) p619x26_27 p619x27_28
private theorem p619x28_29 : Sum (page 619) 896 32 102240 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p619x29_30 : Sum (page 619) 928 15 251467 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p619x28_30 : Sum (page 619) 896 47 353707 := join (a:=896) (n:=32) (m:=15) (z:=102240) (w:=251467) p619x28_29 p619x29_30
private theorem p619x26_30 : Sum (page 619) 832 111 306952 := join (a:=832) (n:=64) (m:=47) (z:=(-46755)) (w:=353707) p619x26_28 p619x28_30
private theorem p619x22_30 : Sum (page 619) 704 239 (-300098) := join (a:=704) (n:=128) (m:=111) (z:=(-607050)) (w:=306952) p619x22_26 p619x26_30
private theorem p619x15_30 : Sum (page 619) 480 463 (-90034) := join (a:=480) (n:=224) (m:=239) (z:=210064) (w:=(-300098)) p619x15_22 p619x22_30
private theorem p619x0_30 : Sum (page 619) 0 943 4030 := join (a:=0) (n:=480) (m:=463) (z:=94064) (w:=(-90034)) p619x0_15 p619x15_30
private theorem r619 : Mixed 619 620 := rect_one (certify (K:=1673) (blocks:=943) (s:=26085) (t:=4030) (by decide +kernel) s619x0_9 p619x0_30 (by decide +kernel))
private theorem g619 : Mixed 620 625 := from_sparse (skip_interval (n:=5) (w:=0x10038082e04) (by decide +kernel))
private theorem s625x0_1 : Sum (candidate 625) 1 192 7 := checked (by decide +kernel)
private theorem s625x1_2 : Sum (candidate 625) 193 192 1003 := checked (by decide +kernel)
private theorem s625x0_2 : Sum (candidate 625) 1 384 1010 := join (a:=1) (n:=192) (m:=192) (z:=7) (w:=1003) s625x0_1 s625x1_2
private theorem s625x2_3 : Sum (candidate 625) 385 192 (-8502) := checked (by decide +kernel)
private theorem s625x3_4 : Sum (candidate 625) 577 192 1827 := checked (by decide +kernel)
private theorem s625x2_4 : Sum (candidate 625) 385 384 (-6675) := join (a:=385) (n:=192) (m:=192) (z:=(-8502)) (w:=1827) s625x2_3 s625x3_4
private theorem s625x0_4 : Sum (candidate 625) 1 768 (-5665) := join (a:=1) (n:=384) (m:=384) (z:=1010) (w:=(-6675)) s625x0_2 s625x2_4
private theorem s625x4_5 : Sum (candidate 625) 769 192 13063 := checked (by decide +kernel)
private theorem s625x5_6 : Sum (candidate 625) 961 192 (-8926) := checked (by decide +kernel)
private theorem s625x4_6 : Sum (candidate 625) 769 384 4137 := join (a:=769) (n:=192) (m:=192) (z:=13063) (w:=(-8926)) s625x4_5 s625x5_6
private theorem s625x6_7 : Sum (candidate 625) 1153 192 (-15861) := checked (by decide +kernel)
private theorem s625x7_8 : Sum (candidate 625) 1345 192 26361 := checked (by decide +kernel)
private theorem s625x8_9 : Sum (candidate 625) 1537 129 16755 := checked (by decide +kernel)
private theorem s625x7_9 : Sum (candidate 625) 1345 321 43116 := join (a:=1345) (n:=192) (m:=129) (z:=26361) (w:=16755) s625x7_8 s625x8_9
private theorem s625x6_9 : Sum (candidate 625) 1153 513 27255 := join (a:=1153) (n:=192) (m:=321) (z:=(-15861)) (w:=43116) s625x6_7 s625x7_9
private theorem s625x4_9 : Sum (candidate 625) 769 897 31392 := join (a:=769) (n:=384) (m:=513) (z:=4137) (w:=27255) s625x4_6 s625x6_9
private theorem s625x0_9 : Sum (candidate 625) 1 1665 25727 := join (a:=1) (n:=768) (m:=897) (z:=(-5665)) (w:=31392) s625x0_4 s625x4_9
private theorem p625x0_1 : Sum (page 625) 0 32 1473954 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p625x1_2 : Sum (page 625) 32 32 (-1187816) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p625x2_3 : Sum (page 625) 64 32 (-1517732) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p625x1_3 : Sum (page 625) 32 64 (-2705548) := join (a:=32) (n:=32) (m:=32) (z:=(-1187816)) (w:=(-1517732)) p625x1_2 p625x2_3
private theorem p625x0_3 : Sum (page 625) 0 96 (-1231594) := join (a:=0) (n:=32) (m:=64) (z:=1473954) (w:=(-2705548)) p625x0_1 p625x1_3
private theorem p625x3_4 : Sum (page 625) 96 32 1076459 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p625x4_5 : Sum (page 625) 128 32 160001 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p625x3_5 : Sum (page 625) 96 64 1236460 := join (a:=96) (n:=32) (m:=32) (z:=1076459) (w:=160001) p625x3_4 p625x4_5
private theorem p625x5_6 : Sum (page 625) 160 32 51843 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p625x6_7 : Sum (page 625) 192 32 (-701163) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p625x5_7 : Sum (page 625) 160 64 (-649320) := join (a:=160) (n:=32) (m:=32) (z:=51843) (w:=(-701163)) p625x5_6 p625x6_7
private theorem p625x3_7 : Sum (page 625) 96 128 587140 := join (a:=96) (n:=64) (m:=64) (z:=1236460) (w:=(-649320)) p625x3_5 p625x5_7
private theorem p625x0_7 : Sum (page 625) 0 224 (-644454) := join (a:=0) (n:=96) (m:=128) (z:=(-1231594)) (w:=587140) p625x0_3 p625x3_7
private theorem p625x7_8 : Sum (page 625) 224 32 773974 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p625x8_9 : Sum (page 625) 256 32 628183 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p625x7_9 : Sum (page 625) 224 64 1402157 := join (a:=224) (n:=32) (m:=32) (z:=773974) (w:=628183) p625x7_8 p625x8_9
private theorem p625x9_10 : Sum (page 625) 288 32 (-1115060) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p625x10_11 : Sum (page 625) 320 32 (-359642) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p625x9_11 : Sum (page 625) 288 64 (-1474702) := join (a:=288) (n:=32) (m:=32) (z:=(-1115060)) (w:=(-359642)) p625x9_10 p625x10_11
private theorem p625x7_11 : Sum (page 625) 224 128 (-72545) := join (a:=224) (n:=64) (m:=64) (z:=1402157) (w:=(-1474702)) p625x7_9 p625x9_11
private theorem p625x11_12 : Sum (page 625) 352 32 670110 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p625x12_13 : Sum (page 625) 384 32 512350 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p625x11_13 : Sum (page 625) 352 64 1182460 := join (a:=352) (n:=32) (m:=32) (z:=670110) (w:=512350) p625x11_12 p625x12_13
private theorem p625x13_14 : Sum (page 625) 416 32 (-15868) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p625x14_15 : Sum (page 625) 448 32 (-356262) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p625x13_15 : Sum (page 625) 416 64 (-372130) := join (a:=416) (n:=32) (m:=32) (z:=(-15868)) (w:=(-356262)) p625x13_14 p625x14_15
private theorem p625x11_15 : Sum (page 625) 352 128 810330 := join (a:=352) (n:=64) (m:=64) (z:=1182460) (w:=(-372130)) p625x11_13 p625x13_15
private theorem p625x7_15 : Sum (page 625) 224 256 737785 := join (a:=224) (n:=128) (m:=128) (z:=(-72545)) (w:=810330) p625x7_11 p625x11_15
private theorem p625x0_15 : Sum (page 625) 0 480 93331 := join (a:=0) (n:=224) (m:=256) (z:=(-644454)) (w:=737785) p625x0_7 p625x7_15
private theorem p625x15_16 : Sum (page 625) 480 32 (-453811) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p625x16_17 : Sum (page 625) 512 32 387901 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p625x17_18 : Sum (page 625) 544 32 (-465191) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p625x16_18 : Sum (page 625) 512 64 (-77290) := join (a:=512) (n:=32) (m:=32) (z:=387901) (w:=(-465191)) p625x16_17 p625x17_18
private theorem p625x15_18 : Sum (page 625) 480 96 (-531101) := join (a:=480) (n:=32) (m:=64) (z:=(-453811)) (w:=(-77290)) p625x15_16 p625x16_18
private theorem p625x18_19 : Sum (page 625) 576 32 (-9132) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p625x19_20 : Sum (page 625) 608 32 777398 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p625x18_20 : Sum (page 625) 576 64 768266 := join (a:=576) (n:=32) (m:=32) (z:=(-9132)) (w:=777398) p625x18_19 p625x19_20
private theorem p625x20_21 : Sum (page 625) 640 32 67874 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p625x21_22 : Sum (page 625) 672 32 (-97023) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p625x20_22 : Sum (page 625) 640 64 (-29149) := join (a:=640) (n:=32) (m:=32) (z:=67874) (w:=(-97023)) p625x20_21 p625x21_22
private theorem p625x18_22 : Sum (page 625) 576 128 739117 := join (a:=576) (n:=64) (m:=64) (z:=768266) (w:=(-29149)) p625x18_20 p625x20_22
private theorem p625x15_22 : Sum (page 625) 480 224 208016 := join (a:=480) (n:=96) (m:=128) (z:=(-531101)) (w:=739117) p625x15_18 p625x18_22
private theorem p625x22_23 : Sum (page 625) 704 32 (-52261) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p625x23_24 : Sum (page 625) 736 32 (-159711) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p625x22_24 : Sum (page 625) 704 64 (-211972) := join (a:=704) (n:=32) (m:=32) (z:=(-52261)) (w:=(-159711)) p625x22_23 p625x23_24
private theorem p625x24_25 : Sum (page 625) 768 32 (-226635) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p625x25_26 : Sum (page 625) 800 32 (-162567) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p625x24_26 : Sum (page 625) 768 64 (-389202) := join (a:=768) (n:=32) (m:=32) (z:=(-226635)) (w:=(-162567)) p625x24_25 p625x25_26
private theorem p625x22_26 : Sum (page 625) 704 128 (-601174) := join (a:=704) (n:=64) (m:=64) (z:=(-211972)) (w:=(-389202)) p625x22_24 p625x24_26
private theorem p625x26_27 : Sum (page 625) 832 32 89415 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p625x27_28 : Sum (page 625) 864 32 (-135834) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p625x26_28 : Sum (page 625) 832 64 (-46419) := join (a:=832) (n:=32) (m:=32) (z:=89415) (w:=(-135834)) p625x26_27 p625x27_28
private theorem p625x28_29 : Sum (page 625) 896 32 101284 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p625x29_30 : Sum (page 625) 928 10 227561 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p625x28_30 : Sum (page 625) 896 42 328845 := join (a:=896) (n:=32) (m:=10) (z:=101284) (w:=227561) p625x28_29 p625x29_30
private theorem p625x26_30 : Sum (page 625) 832 106 282426 := join (a:=832) (n:=64) (m:=42) (z:=(-46419)) (w:=328845) p625x26_28 p625x28_30
private theorem p625x22_30 : Sum (page 625) 704 234 (-318748) := join (a:=704) (n:=128) (m:=106) (z:=(-601174)) (w:=282426) p625x22_26 p625x26_30
private theorem p625x15_30 : Sum (page 625) 480 458 (-110732) := join (a:=480) (n:=224) (m:=234) (z:=208016) (w:=(-318748)) p625x15_22 p625x22_30
private theorem p625x0_30 : Sum (page 625) 0 938 (-17401) := join (a:=0) (n:=480) (m:=458) (z:=93331) (w:=(-110732)) p625x0_15 p625x15_30
private theorem r625 : Mixed 625 626 := rect_one (certify (K:=1665) (blocks:=938) (s:=25727) (t:=(-17401)) (by decide +kernel) s625x0_9 p625x0_30 (by decide +kernel))
private theorem g625 : Mixed 626 631 := from_sparse (skip_interval (n:=5) (w:=0x2088100602) (by decide +kernel))
private theorem s631x0_1 : Sum (candidate 631) 1 192 (-388) := checked (by decide +kernel)
private theorem s631x1_2 : Sum (candidate 631) 193 192 2419 := checked (by decide +kernel)
private theorem s631x0_2 : Sum (candidate 631) 1 384 2031 := join (a:=1) (n:=192) (m:=192) (z:=(-388)) (w:=2419) s631x0_1 s631x1_2
private theorem s631x2_3 : Sum (candidate 631) 385 192 (-8957) := checked (by decide +kernel)
private theorem s631x3_4 : Sum (candidate 631) 577 192 (-1455) := checked (by decide +kernel)
private theorem s631x2_4 : Sum (candidate 631) 385 384 (-10412) := join (a:=385) (n:=192) (m:=192) (z:=(-8957)) (w:=(-1455)) s631x2_3 s631x3_4
private theorem s631x0_4 : Sum (candidate 631) 1 768 (-8381) := join (a:=1) (n:=384) (m:=384) (z:=2031) (w:=(-10412)) s631x0_2 s631x2_4
private theorem s631x4_5 : Sum (candidate 631) 769 192 17032 := checked (by decide +kernel)
private theorem s631x5_6 : Sum (candidate 631) 961 192 (-11353) := checked (by decide +kernel)
private theorem s631x4_6 : Sum (candidate 631) 769 384 5679 := join (a:=769) (n:=192) (m:=192) (z:=17032) (w:=(-11353)) s631x4_5 s631x5_6
private theorem s631x6_7 : Sum (candidate 631) 1153 192 (-16225) := checked (by decide +kernel)
private theorem s631x7_8 : Sum (candidate 631) 1345 192 30505 := checked (by decide +kernel)
private theorem s631x8_9 : Sum (candidate 631) 1537 121 13849 := checked (by decide +kernel)
private theorem s631x7_9 : Sum (candidate 631) 1345 313 44354 := join (a:=1345) (n:=192) (m:=121) (z:=30505) (w:=13849) s631x7_8 s631x8_9
private theorem s631x6_9 : Sum (candidate 631) 1153 505 28129 := join (a:=1153) (n:=192) (m:=313) (z:=(-16225)) (w:=44354) s631x6_7 s631x7_9
private theorem s631x4_9 : Sum (candidate 631) 769 889 33808 := join (a:=769) (n:=384) (m:=505) (z:=5679) (w:=28129) s631x4_6 s631x6_9
private theorem s631x0_9 : Sum (candidate 631) 1 1657 25427 := join (a:=1) (n:=768) (m:=889) (z:=(-8381)) (w:=33808) s631x0_4 s631x4_9
private theorem p631x0_1 : Sum (page 631) 0 32 1459960 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p631x1_2 : Sum (page 631) 32 32 (-1176467) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p631x2_3 : Sum (page 631) 64 32 (-1503289) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p631x1_3 : Sum (page 631) 32 64 (-2679756) := join (a:=32) (n:=32) (m:=32) (z:=(-1176467)) (w:=(-1503289)) p631x1_2 p631x2_3
private theorem p631x0_3 : Sum (page 631) 0 96 (-1219796) := join (a:=0) (n:=32) (m:=64) (z:=1459960) (w:=(-2679756)) p631x0_1 p631x1_3
private theorem p631x3_4 : Sum (page 631) 96 32 1066262 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p631x4_5 : Sum (page 631) 128 32 158359 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p631x3_5 : Sum (page 631) 96 64 1224621 := join (a:=96) (n:=32) (m:=32) (z:=1066262) (w:=158359) p631x3_4 p631x4_5
private theorem p631x5_6 : Sum (page 631) 160 32 51374 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p631x6_7 : Sum (page 631) 192 32 (-694505) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p631x5_7 : Sum (page 631) 160 64 (-643131) := join (a:=160) (n:=32) (m:=32) (z:=51374) (w:=(-694505)) p631x5_6 p631x6_7
private theorem p631x3_7 : Sum (page 631) 96 128 581490 := join (a:=96) (n:=64) (m:=64) (z:=1224621) (w:=(-643131)) p631x3_5 p631x5_7
private theorem p631x0_7 : Sum (page 631) 0 224 (-638306) := join (a:=0) (n:=96) (m:=128) (z:=(-1219796)) (w:=581490) p631x0_3 p631x3_7
private theorem p631x7_8 : Sum (page 631) 224 32 766647 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p631x8_9 : Sum (page 631) 256 32 622161 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p631x7_9 : Sum (page 631) 224 64 1388808 := join (a:=224) (n:=32) (m:=32) (z:=766647) (w:=622161) p631x7_8 p631x8_9
private theorem p631x9_10 : Sum (page 631) 288 32 (-1104429) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p631x10_11 : Sum (page 631) 320 32 (-356283) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p631x9_11 : Sum (page 631) 288 64 (-1460712) := join (a:=288) (n:=32) (m:=32) (z:=(-1104429)) (w:=(-356283)) p631x9_10 p631x10_11
private theorem p631x7_11 : Sum (page 631) 224 128 (-71904) := join (a:=224) (n:=64) (m:=64) (z:=1388808) (w:=(-1460712)) p631x7_9 p631x9_11
private theorem p631x11_12 : Sum (page 631) 352 32 663832 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p631x12_13 : Sum (page 631) 384 32 507430 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p631x11_13 : Sum (page 631) 352 64 1171262 := join (a:=352) (n:=32) (m:=32) (z:=663832) (w:=507430) p631x11_12 p631x12_13
private theorem p631x13_14 : Sum (page 631) 416 32 (-15767) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p631x14_15 : Sum (page 631) 448 32 (-352915) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p631x13_15 : Sum (page 631) 416 64 (-368682) := join (a:=416) (n:=32) (m:=32) (z:=(-15767)) (w:=(-352915)) p631x13_14 p631x14_15
private theorem p631x11_15 : Sum (page 631) 352 128 802580 := join (a:=352) (n:=64) (m:=64) (z:=1171262) (w:=(-368682)) p631x11_13 p631x13_15
private theorem p631x7_15 : Sum (page 631) 224 256 730676 := join (a:=224) (n:=128) (m:=128) (z:=(-71904)) (w:=802580) p631x7_11 p631x11_15
private theorem p631x0_15 : Sum (page 631) 0 480 92370 := join (a:=0) (n:=224) (m:=256) (z:=(-638306)) (w:=730676) p631x0_7 p631x7_15
private theorem p631x15_16 : Sum (page 631) 480 32 (-449614) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p631x16_17 : Sum (page 631) 512 32 384158 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p631x17_18 : Sum (page 631) 544 32 (-460761) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p631x16_18 : Sum (page 631) 512 64 (-76603) := join (a:=512) (n:=32) (m:=32) (z:=384158) (w:=(-460761)) p631x16_17 p631x17_18
private theorem p631x15_18 : Sum (page 631) 480 96 (-526217) := join (a:=480) (n:=32) (m:=64) (z:=(-449614)) (w:=(-76603)) p631x15_16 p631x16_18
private theorem p631x18_19 : Sum (page 631) 576 32 (-9089) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p631x19_20 : Sum (page 631) 608 32 770034 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p631x18_20 : Sum (page 631) 576 64 760945 := join (a:=576) (n:=32) (m:=32) (z:=(-9089)) (w:=770034) p631x18_19 p631x19_20
private theorem p631x20_21 : Sum (page 631) 640 32 67247 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p631x21_22 : Sum (page 631) 672 32 (-95978) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p631x20_22 : Sum (page 631) 640 64 (-28731) := join (a:=640) (n:=32) (m:=32) (z:=67247) (w:=(-95978)) p631x20_21 p631x21_22
private theorem p631x18_22 : Sum (page 631) 576 128 732214 := join (a:=576) (n:=64) (m:=64) (z:=760945) (w:=(-28731)) p631x18_20 p631x20_22
private theorem p631x15_22 : Sum (page 631) 480 224 205997 := join (a:=480) (n:=96) (m:=128) (z:=(-526217)) (w:=732214) p631x15_18 p631x18_22
private theorem p631x22_23 : Sum (page 631) 704 32 (-51841) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p631x23_24 : Sum (page 631) 736 32 (-158100) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p631x22_24 : Sum (page 631) 704 64 (-209941) := join (a:=704) (n:=32) (m:=32) (z:=(-51841)) (w:=(-158100)) p631x22_23 p631x23_24
private theorem p631x24_25 : Sum (page 631) 768 32 (-224360) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p631x25_26 : Sum (page 631) 800 32 (-161185) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p631x24_26 : Sum (page 631) 768 64 (-385545) := join (a:=768) (n:=32) (m:=32) (z:=(-224360)) (w:=(-161185)) p631x24_25 p631x25_26
private theorem p631x22_26 : Sum (page 631) 704 128 (-595486) := join (a:=704) (n:=64) (m:=64) (z:=(-209941)) (w:=(-385545)) p631x22_24 p631x24_26
private theorem p631x26_27 : Sum (page 631) 832 32 88585 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p631x27_28 : Sum (page 631) 864 32 (-134542) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p631x26_28 : Sum (page 631) 832 64 (-45957) := join (a:=832) (n:=32) (m:=32) (z:=88585) (w:=(-134542)) p631x26_27 p631x27_28
private theorem p631x28_29 : Sum (page 631) 896 32 100297 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p631x29_30 : Sum (page 631) 928 6 91421 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p631x28_30 : Sum (page 631) 896 38 191718 := join (a:=896) (n:=32) (m:=6) (z:=100297) (w:=91421) p631x28_29 p631x29_30
private theorem p631x26_30 : Sum (page 631) 832 102 145761 := join (a:=832) (n:=64) (m:=38) (z:=(-45957)) (w:=191718) p631x26_28 p631x28_30
private theorem p631x22_30 : Sum (page 631) 704 230 (-449725) := join (a:=704) (n:=128) (m:=102) (z:=(-595486)) (w:=145761) p631x22_26 p631x26_30
private theorem p631x15_30 : Sum (page 631) 480 454 (-243728) := join (a:=480) (n:=224) (m:=230) (z:=205997) (w:=(-449725)) p631x15_22 p631x22_30
private theorem p631x0_30 : Sum (page 631) 0 934 (-151358) := join (a:=0) (n:=480) (m:=454) (z:=92370) (w:=(-243728)) p631x0_15 p631x15_30
private theorem r631 : Mixed 631 632 := rect_one (certify (K:=1657) (blocks:=934) (s:=25427) (t:=(-151358)) (by decide +kernel) s631x0_9 p631x0_30 (by decide +kernel))
private theorem g631 : Mixed 632 641 := from_sparse (skip_interval (n:=9) (w:=0x5048081a04028080608) (by decide +kernel))
private theorem s641x0_1 : Sum (candidate 641) 1 192 (-490) := checked (by decide +kernel)
private theorem s641x1_2 : Sum (candidate 641) 193 192 3185 := checked (by decide +kernel)
private theorem s641x0_2 : Sum (candidate 641) 1 384 2695 := join (a:=1) (n:=192) (m:=192) (z:=(-490)) (w:=3185) s641x0_1 s641x1_2
private theorem s641x2_3 : Sum (candidate 641) 385 192 (-9485) := checked (by decide +kernel)
private theorem s641x3_4 : Sum (candidate 641) 577 192 (-5021) := checked (by decide +kernel)
private theorem s641x2_4 : Sum (candidate 641) 385 384 (-14506) := join (a:=385) (n:=192) (m:=192) (z:=(-9485)) (w:=(-5021)) s641x2_3 s641x3_4
private theorem s641x0_4 : Sum (candidate 641) 1 768 (-11811) := join (a:=1) (n:=384) (m:=384) (z:=2695) (w:=(-14506)) s641x0_2 s641x2_4
private theorem s641x4_5 : Sum (candidate 641) 769 192 22546 := checked (by decide +kernel)
private theorem s641x5_6 : Sum (candidate 641) 961 192 (-13413) := checked (by decide +kernel)
private theorem s641x4_6 : Sum (candidate 641) 769 384 9133 := join (a:=769) (n:=192) (m:=192) (z:=22546) (w:=(-13413)) s641x4_5 s641x5_6
private theorem s641x6_7 : Sum (candidate 641) 1153 192 (-16396) := checked (by decide +kernel)
private theorem s641x7_8 : Sum (candidate 641) 1345 192 32728 := checked (by decide +kernel)
private theorem s641x8_9 : Sum (candidate 641) 1537 109 9874 := checked (by decide +kernel)
private theorem s641x7_9 : Sum (candidate 641) 1345 301 42602 := join (a:=1345) (n:=192) (m:=109) (z:=32728) (w:=9874) s641x7_8 s641x8_9
private theorem s641x6_9 : Sum (candidate 641) 1153 493 26206 := join (a:=1153) (n:=192) (m:=301) (z:=(-16396)) (w:=42602) s641x6_7 s641x7_9
private theorem s641x4_9 : Sum (candidate 641) 769 877 35339 := join (a:=769) (n:=384) (m:=493) (z:=9133) (w:=26206) s641x4_6 s641x6_9
private theorem s641x0_9 : Sum (candidate 641) 1 1645 23528 := join (a:=1) (n:=768) (m:=877) (z:=(-11811)) (w:=35339) s641x0_4 s641x4_9
private theorem p641x0_1 : Sum (page 641) 0 32 1437186 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p641x1_2 : Sum (page 641) 32 32 (-1158104) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p641x2_3 : Sum (page 641) 64 32 (-1479854) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p641x1_3 : Sum (page 641) 32 64 (-2637958) := join (a:=32) (n:=32) (m:=32) (z:=(-1158104)) (w:=(-1479854)) p641x1_2 p641x2_3
private theorem p641x0_3 : Sum (page 641) 0 96 (-1200772) := join (a:=0) (n:=32) (m:=64) (z:=1437186) (w:=(-2637958)) p641x0_1 p641x1_3
private theorem p641x3_4 : Sum (page 641) 96 32 1049625 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p641x4_5 : Sum (page 641) 128 32 155903 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p641x3_5 : Sum (page 641) 96 64 1205528 := join (a:=96) (n:=32) (m:=32) (z:=1049625) (w:=155903) p641x3_4 p641x4_5
private theorem p641x5_6 : Sum (page 641) 160 32 50537 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p641x6_7 : Sum (page 641) 192 32 (-683737) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p641x5_7 : Sum (page 641) 160 64 (-633200) := join (a:=160) (n:=32) (m:=32) (z:=50537) (w:=(-683737)) p641x5_6 p641x6_7
private theorem p641x3_7 : Sum (page 641) 96 128 572328 := join (a:=96) (n:=64) (m:=64) (z:=1205528) (w:=(-633200)) p641x3_5 p641x5_7
private theorem p641x0_7 : Sum (page 641) 0 224 (-628444) := join (a:=0) (n:=96) (m:=128) (z:=(-1200772)) (w:=572328) p641x0_3 p641x3_7
private theorem p641x7_8 : Sum (page 641) 224 32 754610 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p641x8_9 : Sum (page 641) 256 32 612424 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p641x9_10 : Sum (page 641) 288 32 (-1087181) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p641x8_10 : Sum (page 641) 256 64 (-474757) := join (a:=256) (n:=32) (m:=32) (z:=612424) (w:=(-1087181)) p641x8_9 p641x9_10
private theorem p641x7_10 : Sum (page 641) 224 96 279853 := join (a:=224) (n:=32) (m:=64) (z:=754610) (w:=(-474757)) p641x7_8 p641x8_10
private theorem p641x10_11 : Sum (page 641) 320 32 (-350677) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p641x11_12 : Sum (page 641) 352 32 653362 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p641x10_12 : Sum (page 641) 320 64 302685 := join (a:=320) (n:=32) (m:=32) (z:=(-350677)) (w:=653362) p641x10_11 p641x11_12
private theorem p641x12_13 : Sum (page 641) 384 32 499549 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p641x13_14 : Sum (page 641) 416 32 (-15510) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p641x12_14 : Sum (page 641) 384 64 484039 := join (a:=384) (n:=32) (m:=32) (z:=499549) (w:=(-15510)) p641x12_13 p641x13_14
private theorem p641x10_14 : Sum (page 641) 320 128 786724 := join (a:=320) (n:=64) (m:=64) (z:=302685) (w:=484039) p641x10_12 p641x12_14
private theorem p641x7_14 : Sum (page 641) 224 224 1066577 := join (a:=224) (n:=96) (m:=128) (z:=279853) (w:=786724) p641x7_10 p641x10_14
private theorem p641x0_14 : Sum (page 641) 0 448 438133 := join (a:=0) (n:=224) (m:=224) (z:=(-628444)) (w:=1066577) p641x0_7 p641x7_14
private theorem p641x14_15 : Sum (page 641) 448 32 (-347398) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p641x15_16 : Sum (page 641) 480 32 (-442516) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p641x16_17 : Sum (page 641) 512 32 378211 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p641x15_17 : Sum (page 641) 480 64 (-64305) := join (a:=480) (n:=32) (m:=32) (z:=(-442516)) (w:=378211) p641x15_16 p641x16_17
private theorem p641x14_17 : Sum (page 641) 448 96 (-411703) := join (a:=448) (n:=32) (m:=64) (z:=(-347398)) (w:=(-64305)) p641x14_15 p641x15_17
private theorem p641x17_18 : Sum (page 641) 544 32 (-453553) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p641x18_19 : Sum (page 641) 576 32 (-8969) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p641x17_19 : Sum (page 641) 544 64 (-462522) := join (a:=544) (n:=32) (m:=32) (z:=(-453553)) (w:=(-8969)) p641x17_18 p641x18_19
private theorem p641x19_20 : Sum (page 641) 608 32 758009 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p641x20_21 : Sum (page 641) 640 32 66178 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p641x19_21 : Sum (page 641) 608 64 824187 := join (a:=608) (n:=32) (m:=32) (z:=758009) (w:=66178) p641x19_20 p641x20_21
private theorem p641x17_21 : Sum (page 641) 544 128 361665 := join (a:=544) (n:=64) (m:=64) (z:=(-462522)) (w:=824187) p641x17_19 p641x19_21
private theorem p641x14_21 : Sum (page 641) 448 224 (-50038) := join (a:=448) (n:=96) (m:=128) (z:=(-411703)) (w:=361665) p641x14_17 p641x17_21
private theorem p641x21_22 : Sum (page 641) 672 32 (-94567) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p641x22_23 : Sum (page 641) 704 32 (-50951) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p641x21_23 : Sum (page 641) 672 64 (-145518) := join (a:=672) (n:=32) (m:=32) (z:=(-94567)) (w:=(-50951)) p641x21_22 p641x22_23
private theorem p641x23_24 : Sum (page 641) 736 32 (-155687) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p641x24_25 : Sum (page 641) 768 32 (-220900) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p641x23_25 : Sum (page 641) 736 64 (-376587) := join (a:=736) (n:=32) (m:=32) (z:=(-155687)) (w:=(-220900)) p641x23_24 p641x24_25
private theorem p641x21_25 : Sum (page 641) 672 128 (-522105) := join (a:=672) (n:=64) (m:=64) (z:=(-145518)) (w:=(-376587)) p641x21_23 p641x23_25
private theorem p641x25_26 : Sum (page 641) 800 32 (-158575) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p641x26_27 : Sum (page 641) 832 32 87187 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p641x25_27 : Sum (page 641) 800 64 (-71388) := join (a:=800) (n:=32) (m:=32) (z:=(-158575)) (w:=87187) p641x25_26 p641x26_27
private theorem p641x27_28 : Sum (page 641) 864 32 (-132429) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p641x28_29 : Sum (page 641) 896 30 19845 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p641x27_29 : Sum (page 641) 864 62 (-112584) := join (a:=864) (n:=32) (m:=30) (z:=(-132429)) (w:=19845) p641x27_28 p641x28_29
private theorem p641x25_29 : Sum (page 641) 800 126 (-183972) := join (a:=800) (n:=64) (m:=62) (z:=(-71388)) (w:=(-112584)) p641x25_27 p641x27_29
private theorem p641x21_29 : Sum (page 641) 672 254 (-706077) := join (a:=672) (n:=128) (m:=126) (z:=(-522105)) (w:=(-183972)) p641x21_25 p641x25_29
private theorem p641x14_29 : Sum (page 641) 448 478 (-756115) := join (a:=448) (n:=224) (m:=254) (z:=(-50038)) (w:=(-706077)) p641x14_21 p641x21_29
private theorem p641x0_29 : Sum (page 641) 0 926 (-317982) := join (a:=0) (n:=448) (m:=478) (z:=438133) (w:=(-756115)) p641x0_14 p641x14_29
private theorem r641 : Mixed 641 642 := rect_one (certify (K:=1645) (blocks:=926) (s:=23528) (t:=(-317982)) (by decide +kernel) s641x0_9 p641x0_29 (by decide +kernel))
private theorem g641 : Mixed 642 643 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s643x0_1 : Sum (candidate 643) 1 192 655 := checked (by decide +kernel)
private theorem s643x1_2 : Sum (candidate 643) 193 192 2737 := checked (by decide +kernel)
private theorem s643x0_2 : Sum (candidate 643) 1 384 3392 := join (a:=1) (n:=192) (m:=192) (z:=655) (w:=2737) s643x0_1 s643x1_2
private theorem s643x2_3 : Sum (candidate 643) 385 192 (-9734) := checked (by decide +kernel)
private theorem s643x3_4 : Sum (candidate 643) 577 192 (-5849) := checked (by decide +kernel)
private theorem s643x2_4 : Sum (candidate 643) 385 384 (-15583) := join (a:=385) (n:=192) (m:=192) (z:=(-9734)) (w:=(-5849)) s643x2_3 s643x3_4
private theorem s643x0_4 : Sum (candidate 643) 1 768 (-12191) := join (a:=1) (n:=384) (m:=384) (z:=3392) (w:=(-15583)) s643x0_2 s643x2_4
private theorem s643x4_5 : Sum (candidate 643) 769 192 23854 := checked (by decide +kernel)
private theorem s643x5_6 : Sum (candidate 643) 961 192 (-14198) := checked (by decide +kernel)
private theorem s643x4_6 : Sum (candidate 643) 769 384 9656 := join (a:=769) (n:=192) (m:=192) (z:=23854) (w:=(-14198)) s643x4_5 s643x5_6
private theorem s643x6_7 : Sum (candidate 643) 1153 192 (-15954) := checked (by decide +kernel)
private theorem s643x7_8 : Sum (candidate 643) 1345 192 33149 := checked (by decide +kernel)
private theorem s643x8_9 : Sum (candidate 643) 1537 105 8670 := checked (by decide +kernel)
private theorem s643x7_9 : Sum (candidate 643) 1345 297 41819 := join (a:=1345) (n:=192) (m:=105) (z:=33149) (w:=8670) s643x7_8 s643x8_9
private theorem s643x6_9 : Sum (candidate 643) 1153 489 25865 := join (a:=1153) (n:=192) (m:=297) (z:=(-15954)) (w:=41819) s643x6_7 s643x7_9
private theorem s643x4_9 : Sum (candidate 643) 769 873 35521 := join (a:=769) (n:=384) (m:=489) (z:=9656) (w:=25865) s643x4_6 s643x6_9
private theorem s643x0_9 : Sum (candidate 643) 1 1641 23330 := join (a:=1) (n:=768) (m:=873) (z:=(-12191)) (w:=35521) s643x0_4 s643x4_9
private theorem p643x0_1 : Sum (page 643) 0 32 1432687 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p643x1_2 : Sum (page 643) 32 32 (-1154521) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p643x2_3 : Sum (page 643) 64 32 (-1475215) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p643x1_3 : Sum (page 643) 32 64 (-2629736) := join (a:=32) (n:=32) (m:=32) (z:=(-1154521)) (w:=(-1475215)) p643x1_2 p643x2_3
private theorem p643x0_3 : Sum (page 643) 0 96 (-1197049) := join (a:=0) (n:=32) (m:=64) (z:=1432687) (w:=(-2629736)) p643x0_1 p643x1_3
private theorem p643x3_4 : Sum (page 643) 96 32 1046369 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p643x4_5 : Sum (page 643) 128 32 155499 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p643x3_5 : Sum (page 643) 96 64 1201868 := join (a:=96) (n:=32) (m:=32) (z:=1046369) (w:=155499) p643x3_4 p643x4_5
private theorem p643x5_6 : Sum (page 643) 160 32 50400 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p643x6_7 : Sum (page 643) 192 32 (-681508) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p643x5_7 : Sum (page 643) 160 64 (-631108) := join (a:=160) (n:=32) (m:=32) (z:=50400) (w:=(-681508)) p643x5_6 p643x6_7
private theorem p643x3_7 : Sum (page 643) 96 128 570760 := join (a:=96) (n:=64) (m:=64) (z:=1201868) (w:=(-631108)) p643x3_5 p643x5_7
private theorem p643x0_7 : Sum (page 643) 0 224 (-626289) := join (a:=0) (n:=96) (m:=128) (z:=(-1197049)) (w:=570760) p643x0_3 p643x3_7
private theorem p643x7_8 : Sum (page 643) 224 32 752221 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p643x8_9 : Sum (page 643) 256 32 610484 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p643x9_10 : Sum (page 643) 288 32 (-1083812) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p643x8_10 : Sum (page 643) 256 64 (-473328) := join (a:=256) (n:=32) (m:=32) (z:=610484) (w:=(-1083812)) p643x8_9 p643x9_10
private theorem p643x7_10 : Sum (page 643) 224 96 278893 := join (a:=224) (n:=32) (m:=64) (z:=752221) (w:=(-473328)) p643x7_8 p643x8_10
private theorem p643x10_11 : Sum (page 643) 320 32 (-349635) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p643x11_12 : Sum (page 643) 352 32 651297 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p643x10_12 : Sum (page 643) 320 64 301662 := join (a:=320) (n:=32) (m:=32) (z:=(-349635)) (w:=651297) p643x10_11 p643x11_12
private theorem p643x12_13 : Sum (page 643) 384 32 497960 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p643x13_14 : Sum (page 643) 416 32 (-15555) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p643x12_14 : Sum (page 643) 384 64 482405 := join (a:=384) (n:=32) (m:=32) (z:=497960) (w:=(-15555)) p643x12_13 p643x13_14
private theorem p643x10_14 : Sum (page 643) 320 128 784067 := join (a:=320) (n:=64) (m:=64) (z:=301662) (w:=482405) p643x10_12 p643x12_14
private theorem p643x7_14 : Sum (page 643) 224 224 1062960 := join (a:=224) (n:=96) (m:=128) (z:=278893) (w:=784067) p643x7_10 p643x10_14
private theorem p643x0_14 : Sum (page 643) 0 448 436671 := join (a:=0) (n:=224) (m:=224) (z:=(-626289)) (w:=1062960) p643x0_7 p643x7_14
private theorem p643x14_15 : Sum (page 643) 448 32 (-346293) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p643x15_16 : Sum (page 643) 480 32 (-441117) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p643x16_17 : Sum (page 643) 512 32 377134 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p643x15_17 : Sum (page 643) 480 64 (-63983) := join (a:=480) (n:=32) (m:=32) (z:=(-441117)) (w:=377134) p643x15_16 p643x16_17
private theorem p643x14_17 : Sum (page 643) 448 96 (-410276) := join (a:=448) (n:=32) (m:=64) (z:=(-346293)) (w:=(-63983)) p643x14_15 p643x15_17
private theorem p643x17_18 : Sum (page 643) 544 32 (-452233) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p643x18_19 : Sum (page 643) 576 32 (-9046) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p643x17_19 : Sum (page 643) 544 64 (-461279) := join (a:=544) (n:=32) (m:=32) (z:=(-452233)) (w:=(-9046)) p643x17_18 p643x18_19
private theorem p643x19_20 : Sum (page 643) 608 32 755555 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p643x20_21 : Sum (page 643) 640 32 65957 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p643x19_21 : Sum (page 643) 608 64 821512 := join (a:=608) (n:=32) (m:=32) (z:=755555) (w:=65957) p643x19_20 p643x20_21
private theorem p643x17_21 : Sum (page 643) 544 128 360233 := join (a:=544) (n:=64) (m:=64) (z:=(-461279)) (w:=821512) p643x17_19 p643x19_21
private theorem p643x14_21 : Sum (page 643) 448 224 (-50043) := join (a:=448) (n:=96) (m:=128) (z:=(-410276)) (w:=360233) p643x14_17 p643x17_21
private theorem p643x21_22 : Sum (page 643) 672 32 (-94237) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p643x22_23 : Sum (page 643) 704 32 (-50846) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p643x21_23 : Sum (page 643) 672 64 (-145083) := join (a:=672) (n:=32) (m:=32) (z:=(-94237)) (w:=(-50846)) p643x21_22 p643x22_23
private theorem p643x23_24 : Sum (page 643) 736 32 (-155129) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p643x24_25 : Sum (page 643) 768 32 (-220211) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p643x23_25 : Sum (page 643) 736 64 (-375340) := join (a:=736) (n:=32) (m:=32) (z:=(-155129)) (w:=(-220211)) p643x23_24 p643x24_25
private theorem p643x21_25 : Sum (page 643) 672 128 (-520423) := join (a:=672) (n:=64) (m:=64) (z:=(-145083)) (w:=(-375340)) p643x21_23 p643x23_25
private theorem p643x25_26 : Sum (page 643) 800 32 (-158061) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p643x26_27 : Sum (page 643) 832 32 86932 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p643x25_27 : Sum (page 643) 800 64 (-71129) := join (a:=800) (n:=32) (m:=32) (z:=(-158061)) (w:=86932) p643x25_26 p643x26_27
private theorem p643x27_28 : Sum (page 643) 864 32 (-131982) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p643x28_29 : Sum (page 643) 896 29 (-34315) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p643x27_29 : Sum (page 643) 864 61 (-166297) := join (a:=864) (n:=32) (m:=29) (z:=(-131982)) (w:=(-34315)) p643x27_28 p643x28_29
private theorem p643x25_29 : Sum (page 643) 800 125 (-237426) := join (a:=800) (n:=64) (m:=61) (z:=(-71129)) (w:=(-166297)) p643x25_27 p643x27_29
private theorem p643x21_29 : Sum (page 643) 672 253 (-757849) := join (a:=672) (n:=128) (m:=125) (z:=(-520423)) (w:=(-237426)) p643x21_25 p643x25_29
private theorem p643x14_29 : Sum (page 643) 448 477 (-807892) := join (a:=448) (n:=224) (m:=253) (z:=(-50043)) (w:=(-757849)) p643x14_21 p643x21_29
private theorem p643x0_29 : Sum (page 643) 0 925 (-371221) := join (a:=0) (n:=448) (m:=477) (z:=436671) (w:=(-807892)) p643x0_14 p643x14_29
private theorem r643 : Mixed 643 644 := rect_one (certify (K:=1641) (blocks:=925) (s:=23330) (t:=(-371221)) (by decide +kernel) s643x0_9 p643x0_29 (by decide +kernel))
private theorem g643 : Mixed 644 647 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s647x0_1 : Sum (candidate 647) 1 192 489 := checked (by decide +kernel)
private theorem s647x1_2 : Sum (candidate 647) 193 192 3651 := checked (by decide +kernel)
private theorem s647x0_2 : Sum (candidate 647) 1 384 4140 := join (a:=1) (n:=192) (m:=192) (z:=489) (w:=3651) s647x0_1 s647x1_2
private theorem s647x2_3 : Sum (candidate 647) 385 192 (-9563) := checked (by decide +kernel)
private theorem s647x3_4 : Sum (candidate 647) 577 192 (-8422) := checked (by decide +kernel)
private theorem s647x2_4 : Sum (candidate 647) 385 384 (-17985) := join (a:=385) (n:=192) (m:=192) (z:=(-9563)) (w:=(-8422)) s647x2_3 s647x3_4
private theorem s647x0_4 : Sum (candidate 647) 1 768 (-13845) := join (a:=1) (n:=384) (m:=384) (z:=4140) (w:=(-17985)) s647x0_2 s647x2_4
private theorem s647x4_5 : Sum (candidate 647) 769 192 26482 := checked (by decide +kernel)
private theorem s647x5_6 : Sum (candidate 647) 961 192 (-15794) := checked (by decide +kernel)
private theorem s647x4_6 : Sum (candidate 647) 769 384 10688 := join (a:=769) (n:=192) (m:=192) (z:=26482) (w:=(-15794)) s647x4_5 s647x5_6
private theorem s647x6_7 : Sum (candidate 647) 1153 192 (-14656) := checked (by decide +kernel)
private theorem s647x7_8 : Sum (candidate 647) 1345 192 33748 := checked (by decide +kernel)
private theorem s647x8_9 : Sum (candidate 647) 1537 101 5731 := checked (by decide +kernel)
private theorem s647x7_9 : Sum (candidate 647) 1345 293 39479 := join (a:=1345) (n:=192) (m:=101) (z:=33748) (w:=5731) s647x7_8 s647x8_9
private theorem s647x6_9 : Sum (candidate 647) 1153 485 24823 := join (a:=1153) (n:=192) (m:=293) (z:=(-14656)) (w:=39479) s647x6_7 s647x7_9
private theorem s647x4_9 : Sum (candidate 647) 769 869 35511 := join (a:=769) (n:=384) (m:=485) (z:=10688) (w:=24823) s647x4_6 s647x6_9
private theorem s647x0_9 : Sum (candidate 647) 1 1637 21666 := join (a:=1) (n:=768) (m:=869) (z:=(-13845)) (w:=35511) s647x0_4 s647x4_9
private theorem p647x0_1 : Sum (page 647) 0 32 1423863 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p647x1_2 : Sum (page 647) 32 32 (-1147383) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p647x2_3 : Sum (page 647) 64 32 (-1466090) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p647x1_3 : Sum (page 647) 32 64 (-2613473) := join (a:=32) (n:=32) (m:=32) (z:=(-1147383)) (w:=(-1466090)) p647x1_2 p647x2_3
private theorem p647x0_3 : Sum (page 647) 0 96 (-1189610) := join (a:=0) (n:=32) (m:=64) (z:=1423863) (w:=(-2613473)) p647x0_1 p647x1_3
private theorem p647x3_4 : Sum (page 647) 96 32 1039808 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p647x4_5 : Sum (page 647) 128 32 154531 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p647x3_5 : Sum (page 647) 96 64 1194339 := join (a:=96) (n:=32) (m:=32) (z:=1039808) (w:=154531) p647x3_4 p647x4_5
private theorem p647x5_6 : Sum (page 647) 160 32 50047 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p647x6_7 : Sum (page 647) 192 32 (-677305) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p647x5_7 : Sum (page 647) 160 64 (-627258) := join (a:=160) (n:=32) (m:=32) (z:=50047) (w:=(-677305)) p647x5_6 p647x6_7
private theorem p647x3_7 : Sum (page 647) 96 128 567081 := join (a:=96) (n:=64) (m:=64) (z:=1194339) (w:=(-627258)) p647x3_5 p647x5_7
private theorem p647x0_7 : Sum (page 647) 0 224 (-622529) := join (a:=0) (n:=96) (m:=128) (z:=(-1189610)) (w:=567081) p647x0_3 p647x3_7
private theorem p647x7_8 : Sum (page 647) 224 32 747638 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p647x8_9 : Sum (page 647) 256 32 606781 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p647x9_10 : Sum (page 647) 288 32 (-1077149) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p647x8_10 : Sum (page 647) 256 64 (-470368) := join (a:=256) (n:=32) (m:=32) (z:=606781) (w:=(-1077149)) p647x8_9 p647x9_10
private theorem p647x7_10 : Sum (page 647) 224 96 277270 := join (a:=224) (n:=32) (m:=64) (z:=747638) (w:=(-470368)) p647x7_8 p647x8_10
private theorem p647x10_11 : Sum (page 647) 320 32 (-347373) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p647x11_12 : Sum (page 647) 352 32 647425 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p647x10_12 : Sum (page 647) 320 64 300052 := join (a:=320) (n:=32) (m:=32) (z:=(-347373)) (w:=647425) p647x10_11 p647x11_12
private theorem p647x12_13 : Sum (page 647) 384 32 494917 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p647x13_14 : Sum (page 647) 416 32 (-15416) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p647x12_14 : Sum (page 647) 384 64 479501 := join (a:=384) (n:=32) (m:=32) (z:=494917) (w:=(-15416)) p647x12_13 p647x13_14
private theorem p647x10_14 : Sum (page 647) 320 128 779553 := join (a:=320) (n:=64) (m:=64) (z:=300052) (w:=479501) p647x10_12 p647x12_14
private theorem p647x7_14 : Sum (page 647) 224 224 1056823 := join (a:=224) (n:=96) (m:=128) (z:=277270) (w:=779553) p647x7_10 p647x10_14
private theorem p647x0_14 : Sum (page 647) 0 448 434294 := join (a:=0) (n:=224) (m:=224) (z:=(-622529)) (w:=1056823) p647x0_7 p647x7_14
private theorem p647x14_15 : Sum (page 647) 448 32 (-344200) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p647x15_16 : Sum (page 647) 480 32 (-438369) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p647x16_17 : Sum (page 647) 512 32 374711 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p647x15_17 : Sum (page 647) 480 64 (-63658) := join (a:=480) (n:=32) (m:=32) (z:=(-438369)) (w:=374711) p647x15_16 p647x16_17
private theorem p647x14_17 : Sum (page 647) 448 96 (-407858) := join (a:=448) (n:=32) (m:=64) (z:=(-344200)) (w:=(-63658)) p647x14_15 p647x15_17
private theorem p647x17_18 : Sum (page 647) 544 32 (-449417) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p647x18_19 : Sum (page 647) 576 32 (-8883) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p647x17_19 : Sum (page 647) 544 64 (-458300) := join (a:=544) (n:=32) (m:=32) (z:=(-449417)) (w:=(-8883)) p647x17_18 p647x18_19
private theorem p647x19_20 : Sum (page 647) 608 32 750926 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p647x20_21 : Sum (page 647) 640 32 65534 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p647x19_21 : Sum (page 647) 608 64 816460 := join (a:=608) (n:=32) (m:=32) (z:=750926) (w:=65534) p647x19_20 p647x20_21
private theorem p647x17_21 : Sum (page 647) 544 128 358160 := join (a:=544) (n:=64) (m:=64) (z:=(-458300)) (w:=816460) p647x17_19 p647x19_21
private theorem p647x14_21 : Sum (page 647) 448 224 (-49698) := join (a:=448) (n:=96) (m:=128) (z:=(-407858)) (w:=358160) p647x14_17 p647x17_21
private theorem p647x21_22 : Sum (page 647) 672 32 (-93701) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p647x22_23 : Sum (page 647) 704 32 (-50538) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p647x21_23 : Sum (page 647) 672 64 (-144239) := join (a:=672) (n:=32) (m:=32) (z:=(-93701)) (w:=(-50538)) p647x21_22 p647x22_23
private theorem p647x23_24 : Sum (page 647) 736 32 (-154259) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p647x24_25 : Sum (page 647) 768 32 (-218879) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p647x23_25 : Sum (page 647) 736 64 (-373138) := join (a:=736) (n:=32) (m:=32) (z:=(-154259)) (w:=(-218879)) p647x23_24 p647x24_25
private theorem p647x21_25 : Sum (page 647) 672 128 (-517377) := join (a:=672) (n:=64) (m:=64) (z:=(-144239)) (w:=(-373138)) p647x21_23 p647x23_25
private theorem p647x25_26 : Sum (page 647) 800 32 (-157142) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p647x26_27 : Sum (page 647) 832 32 86370 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p647x25_27 : Sum (page 647) 800 64 (-70772) := join (a:=800) (n:=32) (m:=32) (z:=(-157142)) (w:=86370) p647x25_26 p647x26_27
private theorem p647x27_28 : Sum (page 647) 864 32 (-131217) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p647x28_29 : Sum (page 647) 896 26 (-78138) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p647x27_29 : Sum (page 647) 864 58 (-209355) := join (a:=864) (n:=32) (m:=26) (z:=(-131217)) (w:=(-78138)) p647x27_28 p647x28_29
private theorem p647x25_29 : Sum (page 647) 800 122 (-280127) := join (a:=800) (n:=64) (m:=58) (z:=(-70772)) (w:=(-209355)) p647x25_27 p647x27_29
private theorem p647x21_29 : Sum (page 647) 672 250 (-797504) := join (a:=672) (n:=128) (m:=122) (z:=(-517377)) (w:=(-280127)) p647x21_25 p647x25_29
private theorem p647x14_29 : Sum (page 647) 448 474 (-847202) := join (a:=448) (n:=224) (m:=250) (z:=(-49698)) (w:=(-797504)) p647x14_21 p647x21_29
private theorem p647x0_29 : Sum (page 647) 0 922 (-412908) := join (a:=0) (n:=448) (m:=474) (z:=434294) (w:=(-847202)) p647x0_14 p647x14_29
private theorem r647 : Mixed 647 648 := rect_one (certify (K:=1637) (blocks:=922) (s:=21666) (t:=(-412908)) (by decide +kernel) s647x0_9 p647x0_29 (by decide +kernel))
private theorem g647 : Mixed 648 653 := from_sparse (skip_interval (n:=5) (w:=0x4018081608) (by decide +kernel))
private theorem s653x0_1 : Sum (candidate 653) 1 192 127 := checked (by decide +kernel)
private theorem s653x1_2 : Sum (candidate 653) 193 192 4390 := checked (by decide +kernel)
private theorem s653x0_2 : Sum (candidate 653) 1 384 4517 := join (a:=1) (n:=192) (m:=192) (z:=127) (w:=4390) s653x0_1 s653x1_2
private theorem s653x2_3 : Sum (candidate 653) 385 192 (-9768) := checked (by decide +kernel)
private theorem s653x3_4 : Sum (candidate 653) 577 192 (-10310) := checked (by decide +kernel)
private theorem s653x2_4 : Sum (candidate 653) 385 384 (-20078) := join (a:=385) (n:=192) (m:=192) (z:=(-9768)) (w:=(-10310)) s653x2_3 s653x3_4
private theorem s653x0_4 : Sum (candidate 653) 1 768 (-15561) := join (a:=1) (n:=384) (m:=384) (z:=4517) (w:=(-20078)) s653x0_2 s653x2_4
private theorem s653x4_5 : Sum (candidate 653) 769 192 29062 := checked (by decide +kernel)
private theorem s653x5_6 : Sum (candidate 653) 961 192 (-17384) := checked (by decide +kernel)
private theorem s653x4_6 : Sum (candidate 653) 769 384 11678 := join (a:=769) (n:=192) (m:=192) (z:=29062) (w:=(-17384)) s653x4_5 s653x5_6
private theorem s653x6_7 : Sum (candidate 653) 1153 192 (-14014) := checked (by decide +kernel)
private theorem s653x7_8 : Sum (candidate 653) 1345 192 36228 := checked (by decide +kernel)
private theorem s653x8_9 : Sum (candidate 653) 1537 93 1277 := checked (by decide +kernel)
private theorem s653x7_9 : Sum (candidate 653) 1345 285 37505 := join (a:=1345) (n:=192) (m:=93) (z:=36228) (w:=1277) s653x7_8 s653x8_9
private theorem s653x6_9 : Sum (candidate 653) 1153 477 23491 := join (a:=1153) (n:=192) (m:=285) (z:=(-14014)) (w:=37505) s653x6_7 s653x7_9
private theorem s653x4_9 : Sum (candidate 653) 769 861 35169 := join (a:=769) (n:=384) (m:=477) (z:=11678) (w:=23491) s653x4_6 s653x6_9
private theorem s653x0_9 : Sum (candidate 653) 1 1629 19608 := join (a:=1) (n:=768) (m:=861) (z:=(-15561)) (w:=35169) s653x0_4 s653x4_9
private theorem p653x0_1 : Sum (page 653) 0 32 1410739 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p653x1_2 : Sum (page 653) 32 32 (-1136898) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p653x2_3 : Sum (page 653) 64 32 (-1452652) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p653x1_3 : Sum (page 653) 32 64 (-2589550) := join (a:=32) (n:=32) (m:=32) (z:=(-1136898)) (w:=(-1452652)) p653x1_2 p653x2_3
private theorem p653x0_3 : Sum (page 653) 0 96 (-1178811) := join (a:=0) (n:=32) (m:=64) (z:=1410739) (w:=(-2589550)) p653x0_1 p653x1_3
private theorem p653x3_4 : Sum (page 653) 96 32 1030294 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p653x4_5 : Sum (page 653) 128 32 153046 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p653x3_5 : Sum (page 653) 96 64 1183340 := join (a:=96) (n:=32) (m:=32) (z:=1030294) (w:=153046) p653x3_4 p653x4_5
private theorem p653x5_6 : Sum (page 653) 160 32 49693 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p653x6_7 : Sum (page 653) 192 32 (-671073) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p653x5_7 : Sum (page 653) 160 64 (-621380) := join (a:=160) (n:=32) (m:=32) (z:=49693) (w:=(-671073)) p653x5_6 p653x6_7
private theorem p653x3_7 : Sum (page 653) 96 128 561960 := join (a:=96) (n:=64) (m:=64) (z:=1183340) (w:=(-621380)) p653x3_5 p653x5_7
private theorem p653x0_7 : Sum (page 653) 0 224 (-616851) := join (a:=0) (n:=96) (m:=128) (z:=(-1178811)) (w:=561960) p653x0_3 p653x3_7
private theorem p653x7_8 : Sum (page 653) 224 32 740838 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p653x8_9 : Sum (page 653) 256 32 601256 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p653x9_10 : Sum (page 653) 288 32 (-1067220) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p653x8_10 : Sum (page 653) 256 64 (-465964) := join (a:=256) (n:=32) (m:=32) (z:=601256) (w:=(-1067220)) p653x8_9 p653x9_10
private theorem p653x7_10 : Sum (page 653) 224 96 274874 := join (a:=224) (n:=32) (m:=64) (z:=740838) (w:=(-465964)) p653x7_8 p653x8_10
private theorem p653x10_11 : Sum (page 653) 320 32 (-344228) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p653x11_12 : Sum (page 653) 352 32 641409 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p653x10_12 : Sum (page 653) 320 64 297181 := join (a:=320) (n:=32) (m:=32) (z:=(-344228)) (w:=641409) p653x10_11 p653x11_12
private theorem p653x12_13 : Sum (page 653) 384 32 490394 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p653x13_14 : Sum (page 653) 416 32 (-15218) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p653x12_14 : Sum (page 653) 384 64 475176 := join (a:=384) (n:=32) (m:=32) (z:=490394) (w:=(-15218)) p653x12_13 p653x13_14
private theorem p653x10_14 : Sum (page 653) 320 128 772357 := join (a:=320) (n:=64) (m:=64) (z:=297181) (w:=475176) p653x10_12 p653x12_14
private theorem p653x7_14 : Sum (page 653) 224 224 1047231 := join (a:=224) (n:=96) (m:=128) (z:=274874) (w:=772357) p653x7_10 p653x10_14
private theorem p653x0_14 : Sum (page 653) 0 448 430380 := join (a:=0) (n:=224) (m:=224) (z:=(-616851)) (w:=1047231) p653x0_7 p653x7_14
private theorem p653x14_15 : Sum (page 653) 448 32 (-341041) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p653x15_16 : Sum (page 653) 480 32 (-434413) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p653x16_17 : Sum (page 653) 512 32 371308 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p653x15_17 : Sum (page 653) 480 64 (-63105) := join (a:=480) (n:=32) (m:=32) (z:=(-434413)) (w:=371308) p653x15_16 p653x16_17
private theorem p653x14_17 : Sum (page 653) 448 96 (-404146) := join (a:=448) (n:=32) (m:=64) (z:=(-341041)) (w:=(-63105)) p653x14_15 p653x15_17
private theorem p653x17_18 : Sum (page 653) 544 32 (-445326) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p653x18_19 : Sum (page 653) 576 32 (-8841) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p653x17_19 : Sum (page 653) 544 64 (-454167) := join (a:=544) (n:=32) (m:=32) (z:=(-445326)) (w:=(-8841)) p653x17_18 p653x18_19
private theorem p653x19_20 : Sum (page 653) 608 32 744076 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p653x20_21 : Sum (page 653) 640 32 64944 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p653x19_21 : Sum (page 653) 608 64 809020 := join (a:=608) (n:=32) (m:=32) (z:=744076) (w:=64944) p653x19_20 p653x20_21
private theorem p653x17_21 : Sum (page 653) 544 128 354853 := join (a:=544) (n:=64) (m:=64) (z:=(-454167)) (w:=809020) p653x17_19 p653x19_21
private theorem p653x14_21 : Sum (page 653) 448 224 (-49293) := join (a:=448) (n:=96) (m:=128) (z:=(-404146)) (w:=354853) p653x14_17 p653x17_21
private theorem p653x21_22 : Sum (page 653) 672 32 (-92794) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p653x22_23 : Sum (page 653) 704 32 (-50019) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p653x21_23 : Sum (page 653) 672 64 (-142813) := join (a:=672) (n:=32) (m:=32) (z:=(-92794)) (w:=(-50019)) p653x21_22 p653x22_23
private theorem p653x23_24 : Sum (page 653) 736 32 (-152820) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p653x24_25 : Sum (page 653) 768 32 (-216839) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p653x23_25 : Sum (page 653) 736 64 (-369659) := join (a:=736) (n:=32) (m:=32) (z:=(-152820)) (w:=(-216839)) p653x23_24 p653x24_25
private theorem p653x21_25 : Sum (page 653) 672 128 (-512472) := join (a:=672) (n:=64) (m:=64) (z:=(-142813)) (w:=(-369659)) p653x21_23 p653x23_25
private theorem p653x25_26 : Sum (page 653) 800 32 (-155707) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p653x26_27 : Sum (page 653) 832 32 85668 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p653x25_27 : Sum (page 653) 800 64 (-70039) := join (a:=800) (n:=32) (m:=32) (z:=(-155707)) (w:=85668) p653x25_26 p653x26_27
private theorem p653x27_28 : Sum (page 653) 864 32 (-129940) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p653x28_29 : Sum (page 653) 896 22 (-44994) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p653x27_29 : Sum (page 653) 864 54 (-174934) := join (a:=864) (n:=32) (m:=22) (z:=(-129940)) (w:=(-44994)) p653x27_28 p653x28_29
private theorem p653x25_29 : Sum (page 653) 800 118 (-244973) := join (a:=800) (n:=64) (m:=54) (z:=(-70039)) (w:=(-174934)) p653x25_27 p653x27_29
private theorem p653x21_29 : Sum (page 653) 672 246 (-757445) := join (a:=672) (n:=128) (m:=118) (z:=(-512472)) (w:=(-244973)) p653x21_25 p653x25_29
private theorem p653x14_29 : Sum (page 653) 448 470 (-806738) := join (a:=448) (n:=224) (m:=246) (z:=(-49293)) (w:=(-757445)) p653x14_21 p653x21_29
private theorem p653x0_29 : Sum (page 653) 0 918 (-376358) := join (a:=0) (n:=448) (m:=470) (z:=430380) (w:=(-806738)) p653x0_14 p653x14_29
private theorem r653 : Mixed 653 654 := rect_one (certify (K:=1629) (blocks:=918) (s:=19608) (t:=(-376358)) (by decide +kernel) s653x0_9 p653x0_29 (by decide +kernel))
private theorem g653 : Mixed 654 659 := from_sparse (skip_interval (n:=5) (w:=0x2048400a02) (by decide +kernel))
private theorem s659x0_1 : Sum (candidate 659) 1 192 (-410) := checked (by decide +kernel)
private theorem s659x1_2 : Sum (candidate 659) 193 192 4553 := checked (by decide +kernel)
private theorem s659x0_2 : Sum (candidate 659) 1 384 4143 := join (a:=1) (n:=192) (m:=192) (z:=(-410)) (w:=4553) s659x0_1 s659x1_2
private theorem s659x2_3 : Sum (candidate 659) 385 192 (-9179) := checked (by decide +kernel)
private theorem s659x3_4 : Sum (candidate 659) 577 192 (-12110) := checked (by decide +kernel)
private theorem s659x2_4 : Sum (candidate 659) 385 384 (-21289) := join (a:=385) (n:=192) (m:=192) (z:=(-9179)) (w:=(-12110)) s659x2_3 s659x3_4
private theorem s659x0_4 : Sum (candidate 659) 1 768 (-17146) := join (a:=1) (n:=384) (m:=384) (z:=4143) (w:=(-21289)) s659x0_2 s659x2_4
private theorem s659x4_5 : Sum (candidate 659) 769 192 31811 := checked (by decide +kernel)
private theorem s659x5_6 : Sum (candidate 659) 961 192 (-19739) := checked (by decide +kernel)
private theorem s659x4_6 : Sum (candidate 659) 769 384 12072 := join (a:=769) (n:=192) (m:=192) (z:=31811) (w:=(-19739)) s659x4_5 s659x5_6
private theorem s659x6_7 : Sum (candidate 659) 1153 192 (-12577) := checked (by decide +kernel)
private theorem s659x7_8 : Sum (candidate 659) 1345 192 39327 := checked (by decide +kernel)
private theorem s659x8_9 : Sum (candidate 659) 1537 87 (-4407) := checked (by decide +kernel)
private theorem s659x7_9 : Sum (candidate 659) 1345 279 34920 := join (a:=1345) (n:=192) (m:=87) (z:=39327) (w:=(-4407)) s659x7_8 s659x8_9
private theorem s659x6_9 : Sum (candidate 659) 1153 471 22343 := join (a:=1153) (n:=192) (m:=279) (z:=(-12577)) (w:=34920) s659x6_7 s659x7_9
private theorem s659x4_9 : Sum (candidate 659) 769 855 34415 := join (a:=769) (n:=384) (m:=471) (z:=12072) (w:=22343) s659x4_6 s659x6_9
private theorem s659x0_9 : Sum (candidate 659) 1 1623 17269 := join (a:=1) (n:=768) (m:=855) (z:=(-17146)) (w:=34415) s659x0_4 s659x4_9
private theorem p659x0_1 : Sum (page 659) 0 32 1397909 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p659x1_2 : Sum (page 659) 32 32 (-1126415) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p659x2_3 : Sum (page 659) 64 32 (-1439494) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p659x1_3 : Sum (page 659) 32 64 (-2565909) := join (a:=32) (n:=32) (m:=32) (z:=(-1126415)) (w:=(-1439494)) p659x1_2 p659x2_3
private theorem p659x0_3 : Sum (page 659) 0 96 (-1168000) := join (a:=0) (n:=32) (m:=64) (z:=1397909) (w:=(-2565909)) p659x0_1 p659x1_3
private theorem p659x3_4 : Sum (page 659) 96 32 1020882 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p659x4_5 : Sum (page 659) 128 32 151646 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p659x3_5 : Sum (page 659) 96 64 1172528 := join (a:=96) (n:=32) (m:=32) (z:=1020882) (w:=151646) p659x3_4 p659x4_5
private theorem p659x5_6 : Sum (page 659) 160 32 49207 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p659x6_7 : Sum (page 659) 192 32 (-665029) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p659x5_7 : Sum (page 659) 160 64 (-615822) := join (a:=160) (n:=32) (m:=32) (z:=49207) (w:=(-665029)) p659x5_6 p659x6_7
private theorem p659x3_7 : Sum (page 659) 96 128 556706 := join (a:=96) (n:=64) (m:=64) (z:=1172528) (w:=(-615822)) p659x3_5 p659x5_7
private theorem p659x0_7 : Sum (page 659) 0 224 (-611294) := join (a:=0) (n:=96) (m:=128) (z:=(-1168000)) (w:=556706) p659x0_3 p659x3_7
private theorem p659x7_8 : Sum (page 659) 224 32 734050 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p659x8_9 : Sum (page 659) 256 32 595671 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p659x9_10 : Sum (page 659) 288 32 (-1057489) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p659x8_10 : Sum (page 659) 256 64 (-461818) := join (a:=256) (n:=32) (m:=32) (z:=595671) (w:=(-1057489)) p659x8_9 p659x9_10
private theorem p659x7_10 : Sum (page 659) 224 96 272232 := join (a:=224) (n:=32) (m:=64) (z:=734050) (w:=(-461818)) p659x7_8 p659x8_10
private theorem p659x10_11 : Sum (page 659) 320 32 (-341151) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p659x11_12 : Sum (page 659) 352 32 635670 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p659x10_12 : Sum (page 659) 320 64 294519 := join (a:=320) (n:=32) (m:=32) (z:=(-341151)) (w:=635670) p659x10_11 p659x11_12
private theorem p659x12_13 : Sum (page 659) 384 32 485935 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p659x13_14 : Sum (page 659) 416 32 (-15120) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p659x12_14 : Sum (page 659) 384 64 470815 := join (a:=384) (n:=32) (m:=32) (z:=485935) (w:=(-15120)) p659x12_13 p659x13_14
private theorem p659x10_14 : Sum (page 659) 320 128 765334 := join (a:=320) (n:=64) (m:=64) (z:=294519) (w:=470815) p659x10_12 p659x12_14
private theorem p659x7_14 : Sum (page 659) 224 224 1037566 := join (a:=224) (n:=96) (m:=128) (z:=272232) (w:=765334) p659x7_10 p659x10_14
private theorem p659x0_14 : Sum (page 659) 0 448 426272 := join (a:=0) (n:=224) (m:=224) (z:=(-611294)) (w:=1037566) p659x0_7 p659x7_14
private theorem p659x14_15 : Sum (page 659) 448 32 (-338009) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p659x15_16 : Sum (page 659) 480 32 (-430384) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p659x16_17 : Sum (page 659) 512 32 367950 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p659x15_17 : Sum (page 659) 480 64 (-62434) := join (a:=480) (n:=32) (m:=32) (z:=(-430384)) (w:=367950) p659x15_16 p659x16_17
private theorem p659x14_17 : Sum (page 659) 448 96 (-400443) := join (a:=448) (n:=32) (m:=64) (z:=(-338009)) (w:=(-62434)) p659x14_15 p659x15_17
private theorem p659x17_18 : Sum (page 659) 544 32 (-441197) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p659x18_19 : Sum (page 659) 576 32 (-8719) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p659x17_19 : Sum (page 659) 544 64 (-449916) := join (a:=544) (n:=32) (m:=32) (z:=(-441197)) (w:=(-8719)) p659x17_18 p659x18_19
private theorem p659x19_20 : Sum (page 659) 608 32 737321 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p659x20_21 : Sum (page 659) 640 32 64443 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p659x19_21 : Sum (page 659) 608 64 801764 := join (a:=608) (n:=32) (m:=32) (z:=737321) (w:=64443) p659x19_20 p659x20_21
private theorem p659x17_21 : Sum (page 659) 544 128 351848 := join (a:=544) (n:=64) (m:=64) (z:=(-449916)) (w:=801764) p659x17_19 p659x19_21
private theorem p659x14_21 : Sum (page 659) 448 224 (-48595) := join (a:=448) (n:=96) (m:=128) (z:=(-400443)) (w:=351848) p659x14_17 p659x17_21
private theorem p659x21_22 : Sum (page 659) 672 32 (-91905) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p659x22_23 : Sum (page 659) 704 32 (-49628) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p659x21_23 : Sum (page 659) 672 64 (-141533) := join (a:=672) (n:=32) (m:=32) (z:=(-91905)) (w:=(-49628)) p659x21_22 p659x22_23
private theorem p659x23_24 : Sum (page 659) 736 32 (-151399) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p659x24_25 : Sum (page 659) 768 32 (-214920) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p659x23_25 : Sum (page 659) 736 64 (-366319) := join (a:=736) (n:=32) (m:=32) (z:=(-151399)) (w:=(-214920)) p659x23_24 p659x24_25
private theorem p659x21_25 : Sum (page 659) 672 128 (-507852) := join (a:=672) (n:=64) (m:=64) (z:=(-141533)) (w:=(-366319)) p659x21_23 p659x23_25
private theorem p659x25_26 : Sum (page 659) 800 32 (-154237) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p659x26_27 : Sum (page 659) 832 32 84850 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p659x25_27 : Sum (page 659) 800 64 (-69387) := join (a:=800) (n:=32) (m:=32) (z:=(-154237)) (w:=84850) p659x25_26 p659x26_27
private theorem p659x27_28 : Sum (page 659) 864 32 (-128798) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p659x28_29 : Sum (page 659) 896 17 (-161201) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p659x27_29 : Sum (page 659) 864 49 (-289999) := join (a:=864) (n:=32) (m:=17) (z:=(-128798)) (w:=(-161201)) p659x27_28 p659x28_29
private theorem p659x25_29 : Sum (page 659) 800 113 (-359386) := join (a:=800) (n:=64) (m:=49) (z:=(-69387)) (w:=(-289999)) p659x25_27 p659x27_29
private theorem p659x21_29 : Sum (page 659) 672 241 (-867238) := join (a:=672) (n:=128) (m:=113) (z:=(-507852)) (w:=(-359386)) p659x21_25 p659x25_29
private theorem p659x14_29 : Sum (page 659) 448 465 (-915833) := join (a:=448) (n:=224) (m:=241) (z:=(-48595)) (w:=(-867238)) p659x14_21 p659x21_29
private theorem p659x0_29 : Sum (page 659) 0 913 (-489561) := join (a:=0) (n:=448) (m:=465) (z:=426272) (w:=(-915833)) p659x0_14 p659x14_29
private theorem r659 : Mixed 659 660 := rect_one (certify (K:=1623) (blocks:=913) (s:=17269) (t:=(-489561)) (by decide +kernel) s659x0_9 p659x0_29 (by decide +kernel))
private theorem g659 : Mixed 660 661 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s661x0_1 : Sum (candidate 661) 1 192 98 := checked (by decide +kernel)
private theorem s661x1_2 : Sum (candidate 661) 193 192 3891 := checked (by decide +kernel)
private theorem s661x0_2 : Sum (candidate 661) 1 384 3989 := join (a:=1) (n:=192) (m:=192) (z:=98) (w:=3891) s661x0_1 s661x1_2
private theorem s661x2_3 : Sum (candidate 661) 385 192 (-8539) := checked (by decide +kernel)
private theorem s661x3_4 : Sum (candidate 661) 577 192 (-13142) := checked (by decide +kernel)
private theorem s661x2_4 : Sum (candidate 661) 385 384 (-21681) := join (a:=385) (n:=192) (m:=192) (z:=(-8539)) (w:=(-13142)) s661x2_3 s661x3_4
private theorem s661x0_4 : Sum (candidate 661) 1 768 (-17692) := join (a:=1) (n:=384) (m:=384) (z:=3989) (w:=(-21681)) s661x0_2 s661x2_4
private theorem s661x4_5 : Sum (candidate 661) 769 192 32276 := checked (by decide +kernel)
private theorem s661x5_6 : Sum (candidate 661) 961 192 (-19973) := checked (by decide +kernel)
private theorem s661x4_6 : Sum (candidate 661) 769 384 12303 := join (a:=769) (n:=192) (m:=192) (z:=32276) (w:=(-19973)) s661x4_5 s661x5_6
private theorem s661x6_7 : Sum (candidate 661) 1153 192 (-11922) := checked (by decide +kernel)
private theorem s661x7_8 : Sum (candidate 661) 1345 192 40010 := checked (by decide +kernel)
private theorem s661x8_9 : Sum (candidate 661) 1537 83 (-5517) := checked (by decide +kernel)
private theorem s661x7_9 : Sum (candidate 661) 1345 275 34493 := join (a:=1345) (n:=192) (m:=83) (z:=40010) (w:=(-5517)) s661x7_8 s661x8_9
private theorem s661x6_9 : Sum (candidate 661) 1153 467 22571 := join (a:=1153) (n:=192) (m:=275) (z:=(-11922)) (w:=34493) s661x6_7 s661x7_9
private theorem s661x4_9 : Sum (candidate 661) 769 851 34874 := join (a:=769) (n:=384) (m:=467) (z:=12303) (w:=22571) s661x4_6 s661x6_9
private theorem s661x0_9 : Sum (candidate 661) 1 1619 17182 := join (a:=1) (n:=768) (m:=851) (z:=(-17692)) (w:=34874) s661x0_4 s661x4_9
private theorem p661x0_1 : Sum (page 661) 0 32 1393710 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p661x1_2 : Sum (page 661) 32 32 (-1123115) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p661x2_3 : Sum (page 661) 64 32 (-1435065) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p661x1_3 : Sum (page 661) 32 64 (-2558180) := join (a:=32) (n:=32) (m:=32) (z:=(-1123115)) (w:=(-1435065)) p661x1_2 p661x2_3
private theorem p661x0_3 : Sum (page 661) 0 96 (-1164470) := join (a:=0) (n:=32) (m:=64) (z:=1393710) (w:=(-2558180)) p661x0_1 p661x1_3
private theorem p661x3_4 : Sum (page 661) 96 32 1017858 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p661x4_5 : Sum (page 661) 128 32 151223 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p661x3_5 : Sum (page 661) 96 64 1169081 := join (a:=96) (n:=32) (m:=32) (z:=1017858) (w:=151223) p661x3_4 p661x4_5
private theorem p661x5_6 : Sum (page 661) 160 32 49079 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p661x6_7 : Sum (page 661) 192 32 (-662995) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p661x5_7 : Sum (page 661) 160 64 (-613916) := join (a:=160) (n:=32) (m:=32) (z:=49079) (w:=(-662995)) p661x5_6 p661x6_7
private theorem p661x3_7 : Sum (page 661) 96 128 555165 := join (a:=96) (n:=64) (m:=64) (z:=1169081) (w:=(-613916)) p661x3_5 p661x5_7
private theorem p661x0_7 : Sum (page 661) 0 224 (-609305) := join (a:=0) (n:=96) (m:=128) (z:=(-1164470)) (w:=555165) p661x0_3 p661x3_7
private theorem p661x7_8 : Sum (page 661) 224 32 731810 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p661x8_9 : Sum (page 661) 256 32 593875 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p661x9_10 : Sum (page 661) 288 32 (-1054276) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p661x8_10 : Sum (page 661) 256 64 (-460401) := join (a:=256) (n:=32) (m:=32) (z:=593875) (w:=(-1054276)) p661x8_9 p661x9_10
private theorem p661x7_10 : Sum (page 661) 224 96 271409 := join (a:=224) (n:=32) (m:=64) (z:=731810) (w:=(-460401)) p661x7_8 p661x8_10
private theorem p661x10_11 : Sum (page 661) 320 32 (-340200) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p661x11_12 : Sum (page 661) 352 32 633618 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p661x10_12 : Sum (page 661) 320 64 293418 := join (a:=320) (n:=32) (m:=32) (z:=(-340200)) (w:=633618) p661x10_11 p661x11_12
private theorem p661x12_13 : Sum (page 661) 384 32 484449 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p661x13_14 : Sum (page 661) 416 32 (-15046) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p661x12_14 : Sum (page 661) 384 64 469403 := join (a:=384) (n:=32) (m:=32) (z:=484449) (w:=(-15046)) p661x12_13 p661x13_14
private theorem p661x10_14 : Sum (page 661) 320 128 762821 := join (a:=320) (n:=64) (m:=64) (z:=293418) (w:=469403) p661x10_12 p661x12_14
private theorem p661x7_14 : Sum (page 661) 224 224 1034230 := join (a:=224) (n:=96) (m:=128) (z:=271409) (w:=762821) p661x7_10 p661x10_14
private theorem p661x0_14 : Sum (page 661) 0 448 424925 := join (a:=0) (n:=224) (m:=224) (z:=(-609305)) (w:=1034230) p661x0_7 p661x7_14
private theorem p661x14_15 : Sum (page 661) 448 32 (-336900) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p661x15_16 : Sum (page 661) 480 32 (-429061) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p661x16_17 : Sum (page 661) 512 32 366735 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p661x15_17 : Sum (page 661) 480 64 (-62326) := join (a:=480) (n:=32) (m:=32) (z:=(-429061)) (w:=366735) p661x15_16 p661x16_17
private theorem p661x14_17 : Sum (page 661) 448 96 (-399226) := join (a:=448) (n:=32) (m:=64) (z:=(-336900)) (w:=(-62326)) p661x14_15 p661x15_17
private theorem p661x17_18 : Sum (page 661) 544 32 (-439874) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p661x18_19 : Sum (page 661) 576 32 (-8681) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p661x17_19 : Sum (page 661) 544 64 (-448555) := join (a:=544) (n:=32) (m:=32) (z:=(-439874)) (w:=(-8681)) p661x17_18 p661x18_19
private theorem p661x19_20 : Sum (page 661) 608 32 735037 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p661x20_21 : Sum (page 661) 640 32 64238 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p661x19_21 : Sum (page 661) 608 64 799275 := join (a:=608) (n:=32) (m:=32) (z:=735037) (w:=64238) p661x19_20 p661x20_21
private theorem p661x17_21 : Sum (page 661) 544 128 350720 := join (a:=544) (n:=64) (m:=64) (z:=(-448555)) (w:=799275) p661x17_19 p661x19_21
private theorem p661x14_21 : Sum (page 661) 448 224 (-48506) := join (a:=448) (n:=96) (m:=128) (z:=(-399226)) (w:=350720) p661x14_17 p661x17_21
private theorem p661x21_22 : Sum (page 661) 672 32 (-91694) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p661x22_23 : Sum (page 661) 704 32 (-49442) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p661x21_23 : Sum (page 661) 672 64 (-141136) := join (a:=672) (n:=32) (m:=32) (z:=(-91694)) (w:=(-49442)) p661x21_22 p661x22_23
private theorem p661x23_24 : Sum (page 661) 736 32 (-150928) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p661x24_25 : Sum (page 661) 768 32 (-214220) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p661x23_25 : Sum (page 661) 736 64 (-365148) := join (a:=736) (n:=32) (m:=32) (z:=(-150928)) (w:=(-214220)) p661x23_24 p661x24_25
private theorem p661x21_25 : Sum (page 661) 672 128 (-506284) := join (a:=672) (n:=64) (m:=64) (z:=(-141136)) (w:=(-365148)) p661x21_23 p661x23_25
private theorem p661x25_26 : Sum (page 661) 800 32 (-153751) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p661x26_27 : Sum (page 661) 832 32 84511 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p661x25_27 : Sum (page 661) 800 64 (-69240) := join (a:=800) (n:=32) (m:=32) (z:=(-153751)) (w:=84511) p661x25_26 p661x26_27
private theorem p661x27_28 : Sum (page 661) 864 32 (-128463) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p661x28_29 : Sum (page 661) 896 16 (-118648) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p661x27_29 : Sum (page 661) 864 48 (-247111) := join (a:=864) (n:=32) (m:=16) (z:=(-128463)) (w:=(-118648)) p661x27_28 p661x28_29
private theorem p661x25_29 : Sum (page 661) 800 112 (-316351) := join (a:=800) (n:=64) (m:=48) (z:=(-69240)) (w:=(-247111)) p661x25_27 p661x27_29
private theorem p661x21_29 : Sum (page 661) 672 240 (-822635) := join (a:=672) (n:=128) (m:=112) (z:=(-506284)) (w:=(-316351)) p661x21_25 p661x25_29
private theorem p661x14_29 : Sum (page 661) 448 464 (-871141) := join (a:=448) (n:=224) (m:=240) (z:=(-48506)) (w:=(-822635)) p661x14_21 p661x21_29
private theorem p661x0_29 : Sum (page 661) 0 912 (-446216) := join (a:=0) (n:=448) (m:=464) (z:=424925) (w:=(-871141)) p661x0_14 p661x14_29
private theorem r661 : Mixed 661 662 := rect_one (certify (K:=1619) (blocks:=912) (s:=17182) (t:=(-446216)) (by decide +kernel) s661x0_9 p661x0_29 (by decide +kernel))
private theorem g661 : Mixed 662 673 := from_sparse (skip_interval (n:=11) (w:=0x541602018102e02028200602) (by decide +kernel))
private theorem s673x0_1 : Sum (candidate 673) 1 192 (-628) := checked (by decide +kernel)
private theorem s673x1_2 : Sum (candidate 673) 193 192 6018 := checked (by decide +kernel)
private theorem s673x0_2 : Sum (candidate 673) 1 384 5390 := join (a:=1) (n:=192) (m:=192) (z:=(-628)) (w:=6018) s673x0_1 s673x1_2
private theorem s673x2_3 : Sum (candidate 673) 385 192 (-7603) := checked (by decide +kernel)
private theorem s673x3_4 : Sum (candidate 673) 577 192 (-18455) := checked (by decide +kernel)
private theorem s673x2_4 : Sum (candidate 673) 385 384 (-26058) := join (a:=385) (n:=192) (m:=192) (z:=(-7603)) (w:=(-18455)) s673x2_3 s673x3_4
private theorem s673x0_4 : Sum (candidate 673) 1 768 (-20668) := join (a:=1) (n:=384) (m:=384) (z:=5390) (w:=(-26058)) s673x0_2 s673x2_4
private theorem s673x4_5 : Sum (candidate 673) 769 192 34409 := checked (by decide +kernel)
private theorem s673x5_6 : Sum (candidate 673) 961 192 (-21128) := checked (by decide +kernel)
private theorem s673x4_6 : Sum (candidate 673) 769 384 13281 := join (a:=769) (n:=192) (m:=192) (z:=34409) (w:=(-21128)) s673x4_5 s673x5_6
private theorem s673x6_7 : Sum (candidate 673) 1153 192 (-7939) := checked (by decide +kernel)
private theorem s673x7_8 : Sum (candidate 673) 1345 192 39609 := checked (by decide +kernel)
private theorem s673x8_9 : Sum (candidate 673) 1537 69 (-11284) := checked (by decide +kernel)
private theorem s673x7_9 : Sum (candidate 673) 1345 261 28325 := join (a:=1345) (n:=192) (m:=69) (z:=39609) (w:=(-11284)) s673x7_8 s673x8_9
private theorem s673x6_9 : Sum (candidate 673) 1153 453 20386 := join (a:=1153) (n:=192) (m:=261) (z:=(-7939)) (w:=28325) s673x6_7 s673x7_9
private theorem s673x4_9 : Sum (candidate 673) 769 837 33667 := join (a:=769) (n:=384) (m:=453) (z:=13281) (w:=20386) s673x4_6 s673x6_9
private theorem s673x0_9 : Sum (candidate 673) 1 1605 12999 := join (a:=1) (n:=768) (m:=837) (z:=(-20668)) (w:=33667) s673x0_4 s673x4_9
private theorem p673x0_1 : Sum (page 673) 0 32 1368800 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p673x1_2 : Sum (page 673) 32 32 (-1102965) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p673x2_3 : Sum (page 673) 64 32 (-1409428) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p673x1_3 : Sum (page 673) 32 64 (-2512393) := join (a:=32) (n:=32) (m:=32) (z:=(-1102965)) (w:=(-1409428)) p673x1_2 p673x2_3
private theorem p673x0_3 : Sum (page 673) 0 96 (-1143593) := join (a:=0) (n:=32) (m:=64) (z:=1368800) (w:=(-2512393)) p673x0_1 p673x1_3
private theorem p673x3_4 : Sum (page 673) 96 32 999665 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p673x4_5 : Sum (page 673) 128 32 148609 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p673x3_5 : Sum (page 673) 96 64 1148274 := join (a:=96) (n:=32) (m:=32) (z:=999665) (w:=148609) p673x3_4 p673x4_5
private theorem p673x5_6 : Sum (page 673) 160 32 48137 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p673x6_7 : Sum (page 673) 192 32 (-651138) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p673x5_7 : Sum (page 673) 160 64 (-603001) := join (a:=160) (n:=32) (m:=32) (z:=48137) (w:=(-651138)) p673x5_6 p673x6_7
private theorem p673x3_7 : Sum (page 673) 96 128 545273 := join (a:=96) (n:=64) (m:=64) (z:=1148274) (w:=(-603001)) p673x3_5 p673x5_7
private theorem p673x0_7 : Sum (page 673) 0 224 (-598320) := join (a:=0) (n:=96) (m:=128) (z:=(-1143593)) (w:=545273) p673x0_3 p673x3_7
private theorem p673x7_8 : Sum (page 673) 224 32 718737 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p673x8_9 : Sum (page 673) 256 32 583249 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p673x9_10 : Sum (page 673) 288 32 (-1035514) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p673x8_10 : Sum (page 673) 256 64 (-452265) := join (a:=256) (n:=32) (m:=32) (z:=583249) (w:=(-1035514)) p673x8_9 p673x9_10
private theorem p673x7_10 : Sum (page 673) 224 96 266472 := join (a:=224) (n:=32) (m:=64) (z:=718737) (w:=(-452265)) p673x7_8 p673x8_10
private theorem p673x10_11 : Sum (page 673) 320 32 (-334022) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p673x11_12 : Sum (page 673) 352 32 622299 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p673x10_12 : Sum (page 673) 320 64 288277 := join (a:=320) (n:=32) (m:=32) (z:=(-334022)) (w:=622299) p673x10_11 p673x11_12
private theorem p673x12_13 : Sum (page 673) 384 32 475737 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p673x13_14 : Sum (page 673) 416 32 (-14845) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p673x12_14 : Sum (page 673) 384 64 460892 := join (a:=384) (n:=32) (m:=32) (z:=475737) (w:=(-14845)) p673x12_13 p673x13_14
private theorem p673x10_14 : Sum (page 673) 320 128 749169 := join (a:=320) (n:=64) (m:=64) (z:=288277) (w:=460892) p673x10_12 p673x12_14
private theorem p673x7_14 : Sum (page 673) 224 224 1015641 := join (a:=224) (n:=96) (m:=128) (z:=266472) (w:=749169) p673x7_10 p673x10_14
private theorem p673x0_14 : Sum (page 673) 0 448 417321 := join (a:=0) (n:=224) (m:=224) (z:=(-598320)) (w:=1015641) p673x0_7 p673x7_14
private theorem p673x14_15 : Sum (page 673) 448 32 (-330897) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p673x15_16 : Sum (page 673) 480 32 (-421515) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p673x16_17 : Sum (page 673) 512 32 360251 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p673x15_17 : Sum (page 673) 480 64 (-61264) := join (a:=480) (n:=32) (m:=32) (z:=(-421515)) (w:=360251) p673x15_16 p673x16_17
private theorem p673x14_17 : Sum (page 673) 448 96 (-392161) := join (a:=448) (n:=32) (m:=64) (z:=(-330897)) (w:=(-61264)) p673x14_15 p673x15_17
private theorem p673x17_18 : Sum (page 673) 544 32 (-432002) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p673x18_19 : Sum (page 673) 576 32 (-8611) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p673x17_19 : Sum (page 673) 544 64 (-440613) := join (a:=544) (n:=32) (m:=32) (z:=(-432002)) (w:=(-8611)) p673x17_18 p673x18_19
private theorem p673x19_20 : Sum (page 673) 608 32 721899 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p673x20_21 : Sum (page 673) 640 32 63008 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p673x19_21 : Sum (page 673) 608 64 784907 := join (a:=608) (n:=32) (m:=32) (z:=721899) (w:=63008) p673x19_20 p673x20_21
private theorem p673x17_21 : Sum (page 673) 544 128 344294 := join (a:=544) (n:=64) (m:=64) (z:=(-440613)) (w:=784907) p673x17_19 p673x19_21
private theorem p673x14_21 : Sum (page 673) 448 224 (-47867) := join (a:=448) (n:=96) (m:=128) (z:=(-392161)) (w:=344294) p673x14_17 p673x17_21
private theorem p673x21_22 : Sum (page 673) 672 32 (-90055) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p673x22_23 : Sum (page 673) 704 32 (-48572) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p673x21_23 : Sum (page 673) 672 64 (-138627) := join (a:=672) (n:=32) (m:=32) (z:=(-90055)) (w:=(-48572)) p673x21_22 p673x22_23
private theorem p673x23_24 : Sum (page 673) 736 32 (-148275) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p673x24_25 : Sum (page 673) 768 32 (-210421) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p673x23_25 : Sum (page 673) 736 64 (-358696) := join (a:=736) (n:=32) (m:=32) (z:=(-148275)) (w:=(-210421)) p673x23_24 p673x24_25
private theorem p673x21_25 : Sum (page 673) 672 128 (-497323) := join (a:=672) (n:=64) (m:=64) (z:=(-138627)) (w:=(-358696)) p673x21_23 p673x23_25
private theorem p673x25_26 : Sum (page 673) 800 32 (-151007) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p673x26_27 : Sum (page 673) 832 32 83032 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p673x25_27 : Sum (page 673) 800 64 (-67975) := join (a:=800) (n:=32) (m:=32) (z:=(-151007)) (w:=83032) p673x25_26 p673x26_27
private theorem p673x27_28 : Sum (page 673) 864 32 (-126142) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p673x28_29 : Sum (page 673) 896 8 (-235107) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p673x27_29 : Sum (page 673) 864 40 (-361249) := join (a:=864) (n:=32) (m:=8) (z:=(-126142)) (w:=(-235107)) p673x27_28 p673x28_29
private theorem p673x25_29 : Sum (page 673) 800 104 (-429224) := join (a:=800) (n:=64) (m:=40) (z:=(-67975)) (w:=(-361249)) p673x25_27 p673x27_29
private theorem p673x21_29 : Sum (page 673) 672 232 (-926547) := join (a:=672) (n:=128) (m:=104) (z:=(-497323)) (w:=(-429224)) p673x21_25 p673x25_29
private theorem p673x14_29 : Sum (page 673) 448 456 (-974414) := join (a:=448) (n:=224) (m:=232) (z:=(-47867)) (w:=(-926547)) p673x14_21 p673x21_29
private theorem p673x0_29 : Sum (page 673) 0 904 (-557093) := join (a:=0) (n:=448) (m:=456) (z:=417321) (w:=(-974414)) p673x0_14 p673x14_29
private theorem r673 : Mixed 673 674 := rect_one (certify (K:=1605) (blocks:=904) (s:=12999) (t:=(-557093)) (by decide +kernel) s673x0_9 p673x0_29 (by decide +kernel))
private theorem g673 : Mixed 674 677 := from_sparse (skip_interval (n:=3) (w:=0x103202) (by decide +kernel))
private theorem h0_1 : Mixed 397 398 := r397
private theorem h1_2 : Mixed 398 401 := g397
private theorem h2_3 : Mixed 401 402 := r401
private theorem h1_3 : Mixed 398 402 := mixed_join (b:=401) h1_2 h2_3
private theorem h0_3 : Mixed 397 402 := mixed_join (b:=398) h0_1 h1_3
private theorem h3_4 : Mixed 402 409 := g401
private theorem h4_5 : Mixed 409 410 := r409
private theorem h5_6 : Mixed 410 419 := g409
private theorem h4_6 : Mixed 409 419 := mixed_join (b:=410) h4_5 h5_6
private theorem h3_6 : Mixed 402 419 := mixed_join (b:=409) h3_4 h4_6
private theorem h0_6 : Mixed 397 419 := mixed_join (b:=402) h0_3 h3_6
private theorem h6_7 : Mixed 419 420 := r419
private theorem h7_8 : Mixed 420 421 := g419
private theorem h8_9 : Mixed 421 422 := r421
private theorem h7_9 : Mixed 420 422 := mixed_join (b:=421) h7_8 h8_9
private theorem h6_9 : Mixed 419 422 := mixed_join (b:=420) h6_7 h7_9
private theorem h9_10 : Mixed 422 431 := g421
private theorem h10_11 : Mixed 431 432 := r431
private theorem h11_12 : Mixed 432 433 := g431
private theorem h10_12 : Mixed 431 433 := mixed_join (b:=432) h10_11 h11_12
private theorem h9_12 : Mixed 422 433 := mixed_join (b:=431) h9_10 h10_12
private theorem h6_12 : Mixed 419 433 := mixed_join (b:=422) h6_9 h9_12
private theorem h0_12 : Mixed 397 433 := mixed_join (b:=419) h0_6 h6_12
private theorem h12_13 : Mixed 433 434 := r433
private theorem h13_14 : Mixed 434 439 := g433
private theorem h14_15 : Mixed 439 440 := r439
private theorem h13_15 : Mixed 434 440 := mixed_join (b:=439) h13_14 h14_15
private theorem h12_15 : Mixed 433 440 := mixed_join (b:=434) h12_13 h13_15
private theorem h15_16 : Mixed 440 443 := g439
private theorem h16_17 : Mixed 443 444 := r443
private theorem h17_18 : Mixed 444 449 := g443
private theorem h16_18 : Mixed 443 449 := mixed_join (b:=444) h16_17 h17_18
private theorem h15_18 : Mixed 440 449 := mixed_join (b:=443) h15_16 h16_18
private theorem h12_18 : Mixed 433 449 := mixed_join (b:=440) h12_15 h15_18
private theorem h18_19 : Mixed 449 450 := r449
private theorem h19_20 : Mixed 450 457 := g449
private theorem h20_21 : Mixed 457 458 := r457
private theorem h19_21 : Mixed 450 458 := mixed_join (b:=457) h19_20 h20_21
private theorem h18_21 : Mixed 449 458 := mixed_join (b:=450) h18_19 h19_21
private theorem h21_22 : Mixed 458 461 := g457
private theorem h22_23 : Mixed 461 462 := r461
private theorem h23_24 : Mixed 462 463 := g461
private theorem h22_24 : Mixed 461 463 := mixed_join (b:=462) h22_23 h23_24
private theorem h21_24 : Mixed 458 463 := mixed_join (b:=461) h21_22 h22_24
private theorem h18_24 : Mixed 449 463 := mixed_join (b:=458) h18_21 h21_24
private theorem h12_24 : Mixed 433 463 := mixed_join (b:=449) h12_18 h18_24
private theorem h0_24 : Mixed 397 463 := mixed_join (b:=433) h0_12 h12_24
private theorem h24_25 : Mixed 463 464 := r463
private theorem h25_26 : Mixed 464 467 := g463
private theorem h26_27 : Mixed 467 468 := r467
private theorem h25_27 : Mixed 464 468 := mixed_join (b:=467) h25_26 h26_27
private theorem h24_27 : Mixed 463 468 := mixed_join (b:=464) h24_25 h25_27
private theorem h27_28 : Mixed 468 479 := g467
private theorem h28_29 : Mixed 479 480 := r479
private theorem h29_30 : Mixed 480 487 := g479
private theorem h28_30 : Mixed 479 487 := mixed_join (b:=480) h28_29 h29_30
private theorem h27_30 : Mixed 468 487 := mixed_join (b:=479) h27_28 h28_30
private theorem h24_30 : Mixed 463 487 := mixed_join (b:=468) h24_27 h27_30
private theorem h30_31 : Mixed 487 488 := r487
private theorem h31_32 : Mixed 488 491 := g487
private theorem h32_33 : Mixed 491 492 := r491
private theorem h31_33 : Mixed 488 492 := mixed_join (b:=491) h31_32 h32_33
private theorem h30_33 : Mixed 487 492 := mixed_join (b:=488) h30_31 h31_33
private theorem h33_34 : Mixed 492 499 := g491
private theorem h34_35 : Mixed 499 500 := r499
private theorem h35_36 : Mixed 500 503 := g499
private theorem h34_36 : Mixed 499 503 := mixed_join (b:=500) h34_35 h35_36
private theorem h33_36 : Mixed 492 503 := mixed_join (b:=499) h33_34 h34_36
private theorem h30_36 : Mixed 487 503 := mixed_join (b:=492) h30_33 h33_36
private theorem h24_36 : Mixed 463 503 := mixed_join (b:=487) h24_30 h30_36
private theorem h36_37 : Mixed 503 504 := r503
private theorem h37_38 : Mixed 504 509 := g503
private theorem h38_39 : Mixed 509 510 := r509
private theorem h37_39 : Mixed 504 510 := mixed_join (b:=509) h37_38 h38_39
private theorem h36_39 : Mixed 503 510 := mixed_join (b:=504) h36_37 h37_39
private theorem h39_40 : Mixed 510 512 := g509
private theorem h40_41 : Mixed 512 513 := r512
private theorem h41_42 : Mixed 513 521 := g512
private theorem h40_42 : Mixed 512 521 := mixed_join (b:=513) h40_41 h41_42
private theorem h39_42 : Mixed 510 521 := mixed_join (b:=512) h39_40 h40_42
private theorem h36_42 : Mixed 503 521 := mixed_join (b:=510) h36_39 h39_42
private theorem h42_43 : Mixed 521 522 := r521
private theorem h43_44 : Mixed 522 523 := g521
private theorem h44_45 : Mixed 523 524 := r523
private theorem h43_45 : Mixed 522 524 := mixed_join (b:=523) h43_44 h44_45
private theorem h42_45 : Mixed 521 524 := mixed_join (b:=522) h42_43 h43_45
private theorem h45_46 : Mixed 524 529 := g523
private theorem h46_47 : Mixed 529 530 := r529
private theorem h47_48 : Mixed 530 541 := g529
private theorem h46_48 : Mixed 529 541 := mixed_join (b:=530) h46_47 h47_48
private theorem h45_48 : Mixed 524 541 := mixed_join (b:=529) h45_46 h46_48
private theorem h42_48 : Mixed 521 541 := mixed_join (b:=524) h42_45 h45_48
private theorem h36_48 : Mixed 503 541 := mixed_join (b:=521) h36_42 h42_48
private theorem h24_48 : Mixed 463 541 := mixed_join (b:=503) h24_36 h36_48
private theorem h0_48 : Mixed 397 541 := mixed_join (b:=463) h0_24 h24_48
private theorem h48_49 : Mixed 541 542 := r541
private theorem h49_50 : Mixed 542 547 := g541
private theorem h50_51 : Mixed 547 548 := r547
private theorem h49_51 : Mixed 542 548 := mixed_join (b:=547) h49_50 h50_51
private theorem h48_51 : Mixed 541 548 := mixed_join (b:=542) h48_49 h49_51
private theorem h51_52 : Mixed 548 557 := g547
private theorem h52_53 : Mixed 557 558 := r557
private theorem h53_54 : Mixed 558 563 := g557
private theorem h52_54 : Mixed 557 563 := mixed_join (b:=558) h52_53 h53_54
private theorem h51_54 : Mixed 548 563 := mixed_join (b:=557) h51_52 h52_54
private theorem h48_54 : Mixed 541 563 := mixed_join (b:=548) h48_51 h51_54
private theorem h54_55 : Mixed 563 564 := r563
private theorem h55_56 : Mixed 564 569 := g563
private theorem h56_57 : Mixed 569 570 := r569
private theorem h55_57 : Mixed 564 570 := mixed_join (b:=569) h55_56 h56_57
private theorem h54_57 : Mixed 563 570 := mixed_join (b:=564) h54_55 h55_57
private theorem h57_58 : Mixed 570 571 := g569
private theorem h58_59 : Mixed 571 572 := r571
private theorem h59_60 : Mixed 572 577 := g571
private theorem h58_60 : Mixed 571 577 := mixed_join (b:=572) h58_59 h59_60
private theorem h57_60 : Mixed 570 577 := mixed_join (b:=571) h57_58 h58_60
private theorem h54_60 : Mixed 563 577 := mixed_join (b:=570) h54_57 h57_60
private theorem h48_60 : Mixed 541 577 := mixed_join (b:=563) h48_54 h54_60
private theorem h60_61 : Mixed 577 578 := r577
private theorem h61_62 : Mixed 578 587 := g577
private theorem h62_63 : Mixed 587 588 := r587
private theorem h61_63 : Mixed 578 588 := mixed_join (b:=587) h61_62 h62_63
private theorem h60_63 : Mixed 577 588 := mixed_join (b:=578) h60_61 h61_63
private theorem h63_64 : Mixed 588 593 := g587
private theorem h64_65 : Mixed 593 594 := r593
private theorem h65_66 : Mixed 594 599 := g593
private theorem h64_66 : Mixed 593 599 := mixed_join (b:=594) h64_65 h65_66
private theorem h63_66 : Mixed 588 599 := mixed_join (b:=593) h63_64 h64_66
private theorem h60_66 : Mixed 577 599 := mixed_join (b:=588) h60_63 h63_66
private theorem h66_67 : Mixed 599 600 := r599
private theorem h67_68 : Mixed 600 601 := g599
private theorem h68_69 : Mixed 601 602 := r601
private theorem h67_69 : Mixed 600 602 := mixed_join (b:=601) h67_68 h68_69
private theorem h66_69 : Mixed 599 602 := mixed_join (b:=600) h66_67 h67_69
private theorem h69_70 : Mixed 602 607 := g601
private theorem h70_71 : Mixed 607 608 := r607
private theorem h71_72 : Mixed 608 613 := g607
private theorem h70_72 : Mixed 607 613 := mixed_join (b:=608) h70_71 h71_72
private theorem h69_72 : Mixed 602 613 := mixed_join (b:=607) h69_70 h70_72
private theorem h66_72 : Mixed 599 613 := mixed_join (b:=602) h66_69 h69_72
private theorem h60_72 : Mixed 577 613 := mixed_join (b:=599) h60_66 h66_72
private theorem h48_72 : Mixed 541 613 := mixed_join (b:=577) h48_60 h60_72
private theorem h72_73 : Mixed 613 614 := r613
private theorem h73_74 : Mixed 614 617 := g613
private theorem h74_75 : Mixed 617 618 := r617
private theorem h73_75 : Mixed 614 618 := mixed_join (b:=617) h73_74 h74_75
private theorem h72_75 : Mixed 613 618 := mixed_join (b:=614) h72_73 h73_75
private theorem h75_76 : Mixed 618 619 := g617
private theorem h76_77 : Mixed 619 620 := r619
private theorem h77_78 : Mixed 620 625 := g619
private theorem h76_78 : Mixed 619 625 := mixed_join (b:=620) h76_77 h77_78
private theorem h75_78 : Mixed 618 625 := mixed_join (b:=619) h75_76 h76_78
private theorem h72_78 : Mixed 613 625 := mixed_join (b:=618) h72_75 h75_78
private theorem h78_79 : Mixed 625 626 := r625
private theorem h79_80 : Mixed 626 631 := g625
private theorem h80_81 : Mixed 631 632 := r631
private theorem h79_81 : Mixed 626 632 := mixed_join (b:=631) h79_80 h80_81
private theorem h78_81 : Mixed 625 632 := mixed_join (b:=626) h78_79 h79_81
private theorem h81_82 : Mixed 632 641 := g631
private theorem h82_83 : Mixed 641 642 := r641
private theorem h83_84 : Mixed 642 643 := g641
private theorem h82_84 : Mixed 641 643 := mixed_join (b:=642) h82_83 h83_84
private theorem h81_84 : Mixed 632 643 := mixed_join (b:=641) h81_82 h82_84
private theorem h78_84 : Mixed 625 643 := mixed_join (b:=632) h78_81 h81_84
private theorem h72_84 : Mixed 613 643 := mixed_join (b:=625) h72_78 h78_84
private theorem h84_85 : Mixed 643 644 := r643
private theorem h85_86 : Mixed 644 647 := g643
private theorem h86_87 : Mixed 647 648 := r647
private theorem h85_87 : Mixed 644 648 := mixed_join (b:=647) h85_86 h86_87
private theorem h84_87 : Mixed 643 648 := mixed_join (b:=644) h84_85 h85_87
private theorem h87_88 : Mixed 648 653 := g647
private theorem h88_89 : Mixed 653 654 := r653
private theorem h89_90 : Mixed 654 659 := g653
private theorem h88_90 : Mixed 653 659 := mixed_join (b:=654) h88_89 h89_90
private theorem h87_90 : Mixed 648 659 := mixed_join (b:=653) h87_88 h88_90
private theorem h84_90 : Mixed 643 659 := mixed_join (b:=648) h84_87 h87_90
private theorem h90_91 : Mixed 659 660 := r659
private theorem h91_92 : Mixed 660 661 := g659
private theorem h92_93 : Mixed 661 662 := r661
private theorem h91_93 : Mixed 660 662 := mixed_join (b:=661) h91_92 h92_93
private theorem h90_93 : Mixed 659 662 := mixed_join (b:=660) h90_91 h91_93
private theorem h93_94 : Mixed 662 673 := g661
private theorem h94_95 : Mixed 673 674 := r673
private theorem h95_96 : Mixed 674 677 := g673
private theorem h94_96 : Mixed 673 677 := mixed_join (b:=674) h94_95 h95_96
private theorem h93_96 : Mixed 662 677 := mixed_join (b:=673) h93_94 h94_96
private theorem h90_96 : Mixed 659 677 := mixed_join (b:=662) h90_93 h93_96
private theorem h84_96 : Mixed 643 677 := mixed_join (b:=659) h84_90 h90_96
private theorem h72_96 : Mixed 613 677 := mixed_join (b:=643) h72_84 h84_96
private theorem h48_96 : Mixed 541 677 := mixed_join (b:=613) h48_72 h72_96
private theorem h0_96 : Mixed 397 677 := mixed_join (b:=541) h0_48 h48_96
public theorem rows : Mixed 397 677 := h0_96
end ButheNumeric.Rect.RectGroup002
