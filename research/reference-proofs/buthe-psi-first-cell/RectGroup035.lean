module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup035
private theorem s13723x0_1 : Sum (candidate 13723) 1 192 1331 := checked (by decide +kernel)
private theorem s13723x1_2 : Sum (candidate 13723) 193 162 (-3601) := checked (by decide +kernel)
private theorem s13723x0_2 : Sum (candidate 13723) 1 354 (-2270) := join (a:=1) (n:=192) (m:=162) (z:=1331) (w:=(-3601)) s13723x0_1 s13723x1_2
private theorem p13723x0_1 : Sum (page 13723) 0 32 67125 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13723x1_2 : Sum (page 13723) 32 32 (-54155) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13723x2_3 : Sum (page 13723) 64 32 (-69130) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13723x1_3 : Sum (page 13723) 32 64 (-123285) := join (a:=32) (n:=32) (m:=32) (z:=(-54155)) (w:=(-69130)) p13723x1_2 p13723x2_3
private theorem p13723x0_3 : Sum (page 13723) 0 96 (-56160) := join (a:=0) (n:=32) (m:=64) (z:=67125) (w:=(-123285)) p13723x0_1 p13723x1_3
private theorem p13723x3_4 : Sum (page 13723) 96 32 48995 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13723x4_5 : Sum (page 13723) 128 32 7278 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13723x3_5 : Sum (page 13723) 96 64 56273 := join (a:=96) (n:=32) (m:=32) (z:=48995) (w:=7278) p13723x3_4 p13723x4_5
private theorem p13723x5_6 : Sum (page 13723) 160 32 2331 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13723x6_7 : Sum (page 13723) 192 9 9739 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13723x5_7 : Sum (page 13723) 160 41 12070 := join (a:=160) (n:=32) (m:=9) (z:=2331) (w:=9739) p13723x5_6 p13723x6_7
private theorem p13723x3_7 : Sum (page 13723) 96 105 68343 := join (a:=96) (n:=64) (m:=41) (z:=56273) (w:=12070) p13723x3_5 p13723x5_7
private theorem p13723x0_7 : Sum (page 13723) 0 201 12183 := join (a:=0) (n:=96) (m:=105) (z:=(-56160)) (w:=68343) p13723x0_3 p13723x3_7
private theorem r13723 : Mixed 13723 13724 := rect_one (certify (K:=354) (blocks:=201) (s:=(-2270)) (t:=12183) (by decide +kernel) s13723x0_2 p13723x0_7 (by decide +kernel))
private theorem g13723 : Mixed 13724 13729 := from_sparse (skip_interval (n:=5) (w:=0x20038081204) (by decide +kernel))
private theorem s13729x0_1 : Sum (candidate 13729) 1 192 1312 := checked (by decide +kernel)
private theorem s13729x1_2 : Sum (candidate 13729) 193 161 (-3719) := checked (by decide +kernel)
private theorem s13729x0_2 : Sum (candidate 13729) 1 353 (-2407) := join (a:=1) (n:=192) (m:=161) (z:=1312) (w:=(-3719)) s13729x0_1 s13729x1_2
private theorem p13729x0_1 : Sum (page 13729) 0 32 67082 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13729x1_2 : Sum (page 13729) 32 32 (-54070) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13729x2_3 : Sum (page 13729) 64 32 (-69032) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13729x1_3 : Sum (page 13729) 32 64 (-123102) := join (a:=32) (n:=32) (m:=32) (z:=(-54070)) (w:=(-69032)) p13729x1_2 p13729x2_3
private theorem p13729x0_3 : Sum (page 13729) 0 96 (-56020) := join (a:=0) (n:=32) (m:=64) (z:=67082) (w:=(-123102)) p13729x0_1 p13729x1_3
private theorem p13729x3_4 : Sum (page 13729) 96 32 49012 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13729x4_5 : Sum (page 13729) 128 32 7316 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13729x3_5 : Sum (page 13729) 96 64 56328 := join (a:=96) (n:=32) (m:=32) (z:=49012) (w:=7316) p13729x3_4 p13729x4_5
private theorem p13729x5_6 : Sum (page 13729) 160 32 2285 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13729x6_7 : Sum (page 13729) 192 9 9699 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13729x5_7 : Sum (page 13729) 160 41 11984 := join (a:=160) (n:=32) (m:=9) (z:=2285) (w:=9699) p13729x5_6 p13729x6_7
private theorem p13729x3_7 : Sum (page 13729) 96 105 68312 := join (a:=96) (n:=64) (m:=41) (z:=56328) (w:=11984) p13729x3_5 p13729x5_7
private theorem p13729x0_7 : Sum (page 13729) 0 201 12292 := join (a:=0) (n:=96) (m:=105) (z:=(-56020)) (w:=68312) p13729x0_3 p13729x3_7
private theorem r13729 : Mixed 13729 13730 := rect_one (certify (K:=353) (blocks:=201) (s:=(-2407)) (t:=12292) (by decide +kernel) s13729x0_2 p13729x0_7 (by decide +kernel))
private theorem g13729 : Mixed 13730 13751 := from_sparse (skip_interval (n:=21) (w:=0x2018107602028403602038101602018200a020f8100602) (by decide +kernel))
private theorem s13751x0_1 : Sum (candidate 13751) 1 192 1118 := checked (by decide +kernel)
private theorem s13751x1_2 : Sum (candidate 13751) 193 163 (-3463) := checked (by decide +kernel)
private theorem s13751x0_2 : Sum (candidate 13751) 1 355 (-2345) := join (a:=1) (n:=192) (m:=163) (z:=1118) (w:=(-3463)) s13751x0_1 s13751x1_2
private theorem p13751x0_1 : Sum (page 13751) 0 32 66962 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13751x1_2 : Sum (page 13751) 32 32 (-54057) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13751x2_3 : Sum (page 13751) 64 32 (-68906) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13751x1_3 : Sum (page 13751) 32 64 (-122963) := join (a:=32) (n:=32) (m:=32) (z:=(-54057)) (w:=(-68906)) p13751x1_2 p13751x2_3
private theorem p13751x0_3 : Sum (page 13751) 0 96 (-56001) := join (a:=0) (n:=32) (m:=64) (z:=66962) (w:=(-122963)) p13751x0_1 p13751x1_3
private theorem p13751x3_4 : Sum (page 13751) 96 32 48953 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13751x4_5 : Sum (page 13751) 128 32 7302 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13751x3_5 : Sum (page 13751) 96 64 56255 := join (a:=96) (n:=32) (m:=32) (z:=48953) (w:=7302) p13751x3_4 p13751x4_5
private theorem p13751x5_6 : Sum (page 13751) 160 32 2318 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13751x6_7 : Sum (page 13751) 192 8 24269 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13751x5_7 : Sum (page 13751) 160 40 26587 := join (a:=160) (n:=32) (m:=8) (z:=2318) (w:=24269) p13751x5_6 p13751x6_7
private theorem p13751x3_7 : Sum (page 13751) 96 104 82842 := join (a:=96) (n:=64) (m:=40) (z:=56255) (w:=26587) p13751x3_5 p13751x5_7
private theorem p13751x0_7 : Sum (page 13751) 0 200 26841 := join (a:=0) (n:=96) (m:=104) (z:=(-56001)) (w:=82842) p13751x0_3 p13751x3_7
private theorem r13751 : Mixed 13751 13752 := rect_one (certify (K:=355) (blocks:=200) (s:=(-2345)) (t:=26841) (by decide +kernel) s13751x0_2 p13751x0_7 (by decide +kernel))
private theorem g13751 : Mixed 13752 13757 := from_sparse (skip_interval (n:=5) (w:=0x4018082208) (by decide +kernel))
private theorem s13757x0_1 : Sum (candidate 13757) 1 192 1009 := checked (by decide +kernel)
private theorem s13757x1_2 : Sum (candidate 13757) 193 162 (-3514) := checked (by decide +kernel)
private theorem s13757x0_2 : Sum (candidate 13757) 1 354 (-2505) := join (a:=1) (n:=192) (m:=162) (z:=1009) (w:=(-3514)) s13757x0_1 s13757x1_2
private theorem p13757x0_1 : Sum (page 13757) 0 32 66948 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13757x1_2 : Sum (page 13757) 32 32 (-53963) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13757x2_3 : Sum (page 13757) 64 32 (-68941) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13757x1_3 : Sum (page 13757) 32 64 (-122904) := join (a:=32) (n:=32) (m:=32) (z:=(-53963)) (w:=(-68941)) p13757x1_2 p13757x2_3
private theorem p13757x0_3 : Sum (page 13757) 0 96 (-55956) := join (a:=0) (n:=32) (m:=64) (z:=66948) (w:=(-122904)) p13757x0_1 p13757x1_3
private theorem p13757x3_4 : Sum (page 13757) 96 32 48920 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13757x4_5 : Sum (page 13757) 128 32 7314 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13757x3_5 : Sum (page 13757) 96 64 56234 := join (a:=96) (n:=32) (m:=32) (z:=48920) (w:=7314) p13757x3_4 p13757x4_5
private theorem p13757x5_6 : Sum (page 13757) 160 32 2391 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13757x6_7 : Sum (page 13757) 192 8 24263 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13757x5_7 : Sum (page 13757) 160 40 26654 := join (a:=160) (n:=32) (m:=8) (z:=2391) (w:=24263) p13757x5_6 p13757x6_7
private theorem p13757x3_7 : Sum (page 13757) 96 104 82888 := join (a:=96) (n:=64) (m:=40) (z:=56234) (w:=26654) p13757x3_5 p13757x5_7
private theorem p13757x0_7 : Sum (page 13757) 0 200 26932 := join (a:=0) (n:=96) (m:=104) (z:=(-55956)) (w:=82888) p13757x0_3 p13757x3_7
private theorem r13757 : Mixed 13757 13758 := rect_one (certify (K:=354) (blocks:=200) (s:=(-2505)) (t:=26932) (by decide +kernel) s13757x0_2 p13757x0_7 (by decide +kernel))
private theorem g13757 : Mixed 13758 13759 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s13759x0_1 : Sum (candidate 13759) 1 192 1109 := checked (by decide +kernel)
private theorem s13759x1_2 : Sum (candidate 13759) 193 162 (-3500) := checked (by decide +kernel)
private theorem s13759x0_2 : Sum (candidate 13759) 1 354 (-2391) := join (a:=1) (n:=192) (m:=162) (z:=1109) (w:=(-3500)) s13759x0_1 s13759x1_2
private theorem p13759x0_1 : Sum (page 13759) 0 32 66993 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13759x1_2 : Sum (page 13759) 32 32 (-53987) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13759x2_3 : Sum (page 13759) 64 32 (-68885) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13759x1_3 : Sum (page 13759) 32 64 (-122872) := join (a:=32) (n:=32) (m:=32) (z:=(-53987)) (w:=(-68885)) p13759x1_2 p13759x2_3
private theorem p13759x0_3 : Sum (page 13759) 0 96 (-55879) := join (a:=0) (n:=32) (m:=64) (z:=66993) (w:=(-122872)) p13759x0_1 p13759x1_3
private theorem p13759x3_4 : Sum (page 13759) 96 32 48875 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13759x4_5 : Sum (page 13759) 128 32 7243 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13759x3_5 : Sum (page 13759) 96 64 56118 := join (a:=96) (n:=32) (m:=32) (z:=48875) (w:=7243) p13759x3_4 p13759x4_5
private theorem p13759x5_6 : Sum (page 13759) 160 32 2334 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13759x6_7 : Sum (page 13759) 192 8 24245 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13759x5_7 : Sum (page 13759) 160 40 26579 := join (a:=160) (n:=32) (m:=8) (z:=2334) (w:=24245) p13759x5_6 p13759x6_7
private theorem p13759x3_7 : Sum (page 13759) 96 104 82697 := join (a:=96) (n:=64) (m:=40) (z:=56118) (w:=26579) p13759x3_5 p13759x5_7
private theorem p13759x0_7 : Sum (page 13759) 0 200 26818 := join (a:=0) (n:=96) (m:=104) (z:=(-55879)) (w:=82697) p13759x0_3 p13759x3_7
private theorem r13759 : Mixed 13759 13760 := rect_one (certify (K:=354) (blocks:=200) (s:=(-2391)) (t:=26818) (by decide +kernel) s13759x0_2 p13759x0_7 (by decide +kernel))
private theorem g13759 : Mixed 13760 13763 := from_sparse (skip_interval (n:=3) (w:=0x81240) (by decide +kernel))
private theorem s13763x0_1 : Sum (candidate 13763) 1 192 1211 := checked (by decide +kernel)
private theorem s13763x1_2 : Sum (candidate 13763) 193 162 (-3450) := checked (by decide +kernel)
private theorem s13763x0_2 : Sum (candidate 13763) 1 354 (-2239) := join (a:=1) (n:=192) (m:=162) (z:=1211) (w:=(-3450)) s13763x0_1 s13763x1_2
private theorem p13763x0_1 : Sum (page 13763) 0 32 66936 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13763x1_2 : Sum (page 13763) 32 32 (-53945) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13763x2_3 : Sum (page 13763) 64 32 (-68906) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13763x1_3 : Sum (page 13763) 32 64 (-122851) := join (a:=32) (n:=32) (m:=32) (z:=(-53945)) (w:=(-68906)) p13763x1_2 p13763x2_3
private theorem p13763x0_3 : Sum (page 13763) 0 96 (-55915) := join (a:=0) (n:=32) (m:=64) (z:=66936) (w:=(-122851)) p13763x0_1 p13763x1_3
private theorem p13763x3_4 : Sum (page 13763) 96 32 48855 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13763x4_5 : Sum (page 13763) 128 32 7199 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13763x3_5 : Sum (page 13763) 96 64 56054 := join (a:=96) (n:=32) (m:=32) (z:=48855) (w:=7199) p13763x3_4 p13763x4_5
private theorem p13763x5_6 : Sum (page 13763) 160 32 2323 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13763x6_7 : Sum (page 13763) 192 8 24204 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13763x5_7 : Sum (page 13763) 160 40 26527 := join (a:=160) (n:=32) (m:=8) (z:=2323) (w:=24204) p13763x5_6 p13763x6_7
private theorem p13763x3_7 : Sum (page 13763) 96 104 82581 := join (a:=96) (n:=64) (m:=40) (z:=56054) (w:=26527) p13763x3_5 p13763x5_7
private theorem p13763x0_7 : Sum (page 13763) 0 200 26666 := join (a:=0) (n:=96) (m:=104) (z:=(-55915)) (w:=82581) p13763x0_3 p13763x3_7
private theorem r13763 : Mixed 13763 13764 := rect_one (certify (K:=354) (blocks:=200) (s:=(-2239)) (t:=26666) (by decide +kernel) s13763x0_2 p13763x0_7 (by decide +kernel))
private theorem g13763 : Mixed 13764 13781 := from_sparse (skip_interval (n:=17) (w:=0x4048082e100c8080604178086208018080a04) (by decide +kernel))
private theorem s13781x0_1 : Sum (candidate 13781) 1 192 1008 := checked (by decide +kernel)
private theorem s13781x1_2 : Sum (candidate 13781) 193 162 (-3488) := checked (by decide +kernel)
private theorem s13781x0_2 : Sum (candidate 13781) 1 354 (-2480) := join (a:=1) (n:=192) (m:=162) (z:=1008) (w:=(-3488)) s13781x0_1 s13781x1_2
private theorem p13781x0_1 : Sum (page 13781) 0 32 66912 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13781x1_2 : Sum (page 13781) 32 32 (-53863) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13781x2_3 : Sum (page 13781) 64 32 (-68839) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13781x1_3 : Sum (page 13781) 32 64 (-122702) := join (a:=32) (n:=32) (m:=32) (z:=(-53863)) (w:=(-68839)) p13781x1_2 p13781x2_3
private theorem p13781x0_3 : Sum (page 13781) 0 96 (-55790) := join (a:=0) (n:=32) (m:=64) (z:=66912) (w:=(-122702)) p13781x0_1 p13781x1_3
private theorem p13781x3_4 : Sum (page 13781) 96 32 48848 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13781x4_5 : Sum (page 13781) 128 32 7261 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13781x3_5 : Sum (page 13781) 96 64 56109 := join (a:=96) (n:=32) (m:=32) (z:=48848) (w:=7261) p13781x3_4 p13781x4_5
private theorem p13781x5_6 : Sum (page 13781) 160 32 2375 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13781x6_7 : Sum (page 13781) 192 8 24213 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13781x5_7 : Sum (page 13781) 160 40 26588 := join (a:=160) (n:=32) (m:=8) (z:=2375) (w:=24213) p13781x5_6 p13781x6_7
private theorem p13781x3_7 : Sum (page 13781) 96 104 82697 := join (a:=96) (n:=64) (m:=40) (z:=56109) (w:=26588) p13781x3_5 p13781x5_7
private theorem p13781x0_7 : Sum (page 13781) 0 200 26907 := join (a:=0) (n:=96) (m:=104) (z:=(-55790)) (w:=82697) p13781x0_3 p13781x3_7
private theorem r13781 : Mixed 13781 13782 := rect_one (certify (K:=354) (blocks:=200) (s:=(-2480)) (t:=26907) (by decide +kernel) s13781x0_2 p13781x0_7 (by decide +kernel))
private theorem g13781 : Mixed 13782 13789 := from_sparse (skip_interval (n:=7) (w:=0x102202018200e02) (by decide +kernel))
private theorem s13789x0_1 : Sum (candidate 13789) 1 192 1231 := checked (by decide +kernel)
private theorem s13789x1_2 : Sum (candidate 13789) 193 162 (-3562) := checked (by decide +kernel)
private theorem s13789x0_2 : Sum (candidate 13789) 1 354 (-2331) := join (a:=1) (n:=192) (m:=162) (z:=1231) (w:=(-3562)) s13789x0_1 s13789x1_2
private theorem p13789x0_1 : Sum (page 13789) 0 32 66764 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13789x1_2 : Sum (page 13789) 32 32 (-53830) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13789x2_3 : Sum (page 13789) 64 32 (-68734) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13789x1_3 : Sum (page 13789) 32 64 (-122564) := join (a:=32) (n:=32) (m:=32) (z:=(-53830)) (w:=(-68734)) p13789x1_2 p13789x2_3
private theorem p13789x0_3 : Sum (page 13789) 0 96 (-55800) := join (a:=0) (n:=32) (m:=64) (z:=66764) (w:=(-122564)) p13789x0_1 p13789x1_3
private theorem p13789x3_4 : Sum (page 13789) 96 32 48796 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13789x4_5 : Sum (page 13789) 128 32 7214 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13789x3_5 : Sum (page 13789) 96 64 56010 := join (a:=96) (n:=32) (m:=32) (z:=48796) (w:=7214) p13789x3_4 p13789x4_5
private theorem p13789x5_6 : Sum (page 13789) 160 32 2349 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13789x6_7 : Sum (page 13789) 192 8 24199 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13789x5_7 : Sum (page 13789) 160 40 26548 := join (a:=160) (n:=32) (m:=8) (z:=2349) (w:=24199) p13789x5_6 p13789x6_7
private theorem p13789x3_7 : Sum (page 13789) 96 104 82558 := join (a:=96) (n:=64) (m:=40) (z:=56010) (w:=26548) p13789x3_5 p13789x5_7
private theorem p13789x0_7 : Sum (page 13789) 0 200 26758 := join (a:=0) (n:=96) (m:=104) (z:=(-55800)) (w:=82558) p13789x0_3 p13789x3_7
private theorem r13789 : Mixed 13789 13790 := rect_one (certify (K:=354) (blocks:=200) (s:=(-2331)) (t:=26758) (by decide +kernel) s13789x0_2 p13789x0_7 (by decide +kernel))
private theorem g13789 : Mixed 13790 13799 := from_sparse (skip_interval (n:=9) (w:=0x20d8100a02068800602) (by decide +kernel))
private theorem s13799x0_1 : Sum (candidate 13799) 1 192 1419 := checked (by decide +kernel)
private theorem s13799x1_2 : Sum (candidate 13799) 193 161 (-3707) := checked (by decide +kernel)
private theorem s13799x0_2 : Sum (candidate 13799) 1 353 (-2288) := join (a:=1) (n:=192) (m:=161) (z:=1419) (w:=(-3707)) s13799x0_1 s13799x1_2
private theorem p13799x0_1 : Sum (page 13799) 0 32 66783 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13799x1_2 : Sum (page 13799) 32 32 (-53785) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13799x2_3 : Sum (page 13799) 64 32 (-68761) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13799x1_3 : Sum (page 13799) 32 64 (-122546) := join (a:=32) (n:=32) (m:=32) (z:=(-53785)) (w:=(-68761)) p13799x1_2 p13799x2_3
private theorem p13799x0_3 : Sum (page 13799) 0 96 (-55763) := join (a:=0) (n:=32) (m:=64) (z:=66783) (w:=(-122546)) p13799x0_1 p13799x1_3
private theorem p13799x3_4 : Sum (page 13799) 96 32 48704 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13799x4_5 : Sum (page 13799) 128 32 7189 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13799x3_5 : Sum (page 13799) 96 64 55893 := join (a:=96) (n:=32) (m:=32) (z:=48704) (w:=7189) p13799x3_4 p13799x4_5
private theorem p13799x5_6 : Sum (page 13799) 160 32 2366 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13799x6_7 : Sum (page 13799) 192 8 24150 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13799x5_7 : Sum (page 13799) 160 40 26516 := join (a:=160) (n:=32) (m:=8) (z:=2366) (w:=24150) p13799x5_6 p13799x6_7
private theorem p13799x3_7 : Sum (page 13799) 96 104 82409 := join (a:=96) (n:=64) (m:=40) (z:=55893) (w:=26516) p13799x3_5 p13799x5_7
private theorem p13799x0_7 : Sum (page 13799) 0 200 26646 := join (a:=0) (n:=96) (m:=104) (z:=(-55763)) (w:=82409) p13799x0_3 p13799x3_7
private theorem r13799 : Mixed 13799 13800 := rect_one (certify (K:=353) (blocks:=200) (s:=(-2288)) (t:=26646) (by decide +kernel) s13799x0_2 p13799x0_7 (by decide +kernel))
private theorem g13799 : Mixed 13800 13807 := from_sparse (skip_interval (n:=7) (w:=0x80a04018084a08) (by decide +kernel))
private theorem s13807x0_1 : Sum (candidate 13807) 1 192 1252 := checked (by decide +kernel)
private theorem s13807x1_2 : Sum (candidate 13807) 193 161 (-3661) := checked (by decide +kernel)
private theorem s13807x0_2 : Sum (candidate 13807) 1 353 (-2409) := join (a:=1) (n:=192) (m:=161) (z:=1252) (w:=(-3661)) s13807x0_1 s13807x1_2
private theorem p13807x0_1 : Sum (page 13807) 0 32 66704 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13807x1_2 : Sum (page 13807) 32 32 (-53714) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13807x2_3 : Sum (page 13807) 64 32 (-68661) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13807x1_3 : Sum (page 13807) 32 64 (-122375) := join (a:=32) (n:=32) (m:=32) (z:=(-53714)) (w:=(-68661)) p13807x1_2 p13807x2_3
private theorem p13807x0_3 : Sum (page 13807) 0 96 (-55671) := join (a:=0) (n:=32) (m:=64) (z:=66704) (w:=(-122375)) p13807x0_1 p13807x1_3
private theorem p13807x3_4 : Sum (page 13807) 96 32 48726 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13807x4_5 : Sum (page 13807) 128 32 7273 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13807x3_5 : Sum (page 13807) 96 64 55999 := join (a:=96) (n:=32) (m:=32) (z:=48726) (w:=7273) p13807x3_4 p13807x4_5
private theorem p13807x5_6 : Sum (page 13807) 160 32 2326 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13807x6_7 : Sum (page 13807) 192 8 24113 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13807x5_7 : Sum (page 13807) 160 40 26439 := join (a:=160) (n:=32) (m:=8) (z:=2326) (w:=24113) p13807x5_6 p13807x6_7
private theorem p13807x3_7 : Sum (page 13807) 96 104 82438 := join (a:=96) (n:=64) (m:=40) (z:=55999) (w:=26439) p13807x3_5 p13807x5_7
private theorem p13807x0_7 : Sum (page 13807) 0 200 26767 := join (a:=0) (n:=96) (m:=104) (z:=(-55671)) (w:=82438) p13807x0_3 p13807x3_7
private theorem r13807 : Mixed 13807 13808 := rect_one (certify (K:=353) (blocks:=200) (s:=(-2409)) (t:=26767) (by decide +kernel) s13807x0_2 p13807x0_7 (by decide +kernel))
private theorem g13807 : Mixed 13808 13829 := from_sparse (skip_interval (n:=21) (w:=0x401808321b0b8080604068085208048082604038080610) (by decide +kernel))
private theorem s13829x0_1 : Sum (candidate 13829) 1 192 1205 := checked (by decide +kernel)
private theorem s13829x1_2 : Sum (candidate 13829) 193 161 (-3492) := checked (by decide +kernel)
private theorem s13829x0_2 : Sum (candidate 13829) 1 353 (-2287) := join (a:=1) (n:=192) (m:=161) (z:=1205) (w:=(-3492)) s13829x0_1 s13829x1_2
private theorem p13829x0_1 : Sum (page 13829) 0 32 66583 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13829x1_2 : Sum (page 13829) 32 32 (-53665) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13829x2_3 : Sum (page 13829) 64 32 (-68580) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13829x1_3 : Sum (page 13829) 32 64 (-122245) := join (a:=32) (n:=32) (m:=32) (z:=(-53665)) (w:=(-68580)) p13829x1_2 p13829x2_3
private theorem p13829x0_3 : Sum (page 13829) 0 96 (-55662) := join (a:=0) (n:=32) (m:=64) (z:=66583) (w:=(-122245)) p13829x0_1 p13829x1_3
private theorem p13829x3_4 : Sum (page 13829) 96 32 48627 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13829x4_5 : Sum (page 13829) 128 32 7193 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13829x3_5 : Sum (page 13829) 96 64 55820 := join (a:=96) (n:=32) (m:=32) (z:=48627) (w:=7193) p13829x3_4 p13829x4_5
private theorem p13829x5_6 : Sum (page 13829) 160 32 2365 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13829x6_7 : Sum (page 13829) 192 8 24122 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13829x5_7 : Sum (page 13829) 160 40 26487 := join (a:=160) (n:=32) (m:=8) (z:=2365) (w:=24122) p13829x5_6 p13829x6_7
private theorem p13829x3_7 : Sum (page 13829) 96 104 82307 := join (a:=96) (n:=64) (m:=40) (z:=55820) (w:=26487) p13829x3_5 p13829x5_7
private theorem p13829x0_7 : Sum (page 13829) 0 200 26645 := join (a:=0) (n:=96) (m:=104) (z:=(-55662)) (w:=82307) p13829x0_3 p13829x3_7
private theorem r13829 : Mixed 13829 13830 := rect_one (certify (K:=353) (blocks:=200) (s:=(-2287)) (t:=26645) (by decide +kernel) s13829x0_2 p13829x0_7 (by decide +kernel))
private theorem g13829 : Mixed 13830 13831 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s13831x0_1 : Sum (candidate 13831) 1 192 1164 := checked (by decide +kernel)
private theorem s13831x1_2 : Sum (candidate 13831) 193 161 (-3521) := checked (by decide +kernel)
private theorem s13831x0_2 : Sum (candidate 13831) 1 353 (-2357) := join (a:=1) (n:=192) (m:=161) (z:=1164) (w:=(-3521)) s13831x0_1 s13831x1_2
private theorem p13831x0_1 : Sum (page 13831) 0 32 66632 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13831x1_2 : Sum (page 13831) 32 32 (-53688) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13831x2_3 : Sum (page 13831) 64 32 (-68579) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13831x1_3 : Sum (page 13831) 32 64 (-122267) := join (a:=32) (n:=32) (m:=32) (z:=(-53688)) (w:=(-68579)) p13831x1_2 p13831x2_3
private theorem p13831x0_3 : Sum (page 13831) 0 96 (-55635) := join (a:=0) (n:=32) (m:=64) (z:=66632) (w:=(-122267)) p13831x0_1 p13831x1_3
private theorem p13831x3_4 : Sum (page 13831) 96 32 48647 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13831x4_5 : Sum (page 13831) 128 32 7236 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13831x3_5 : Sum (page 13831) 96 64 55883 := join (a:=96) (n:=32) (m:=32) (z:=48647) (w:=7236) p13831x3_4 p13831x4_5
private theorem p13831x5_6 : Sum (page 13831) 160 32 2368 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13831x6_7 : Sum (page 13831) 192 8 24099 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13831x5_7 : Sum (page 13831) 160 40 26467 := join (a:=160) (n:=32) (m:=8) (z:=2368) (w:=24099) p13831x5_6 p13831x6_7
private theorem p13831x3_7 : Sum (page 13831) 96 104 82350 := join (a:=96) (n:=64) (m:=40) (z:=55883) (w:=26467) p13831x3_5 p13831x5_7
private theorem p13831x0_7 : Sum (page 13831) 0 200 26715 := join (a:=0) (n:=96) (m:=104) (z:=(-55635)) (w:=82350) p13831x0_3 p13831x3_7
private theorem r13831 : Mixed 13831 13832 := rect_one (certify (K:=353) (blocks:=200) (s:=(-2357)) (t:=26715) (by decide +kernel) s13831x0_2 p13831x0_7 (by decide +kernel))
private theorem g13831 : Mixed 13832 13841 := from_sparse (skip_interval (n:=9) (w:=0x1001808ca04028081208) (by decide +kernel))
private theorem s13841x0_1 : Sum (candidate 13841) 1 192 1217 := checked (by decide +kernel)
private theorem s13841x1_2 : Sum (candidate 13841) 193 160 (-3488) := checked (by decide +kernel)
private theorem s13841x0_2 : Sum (candidate 13841) 1 352 (-2271) := join (a:=1) (n:=192) (m:=160) (z:=1217) (w:=(-3488)) s13841x0_1 s13841x1_2
private theorem p13841x0_1 : Sum (page 13841) 0 32 66544 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13841x1_2 : Sum (page 13841) 32 32 (-53715) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13841x2_3 : Sum (page 13841) 64 32 (-68460) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13841x1_3 : Sum (page 13841) 32 64 (-122175) := join (a:=32) (n:=32) (m:=32) (z:=(-53715)) (w:=(-68460)) p13841x1_2 p13841x2_3
private theorem p13841x0_3 : Sum (page 13841) 0 96 (-55631) := join (a:=0) (n:=32) (m:=64) (z:=66544) (w:=(-122175)) p13841x0_1 p13841x1_3
private theorem p13841x3_4 : Sum (page 13841) 96 32 48579 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13841x4_5 : Sum (page 13841) 128 32 7220 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13841x3_5 : Sum (page 13841) 96 64 55799 := join (a:=96) (n:=32) (m:=32) (z:=48579) (w:=7220) p13841x3_4 p13841x4_5
private theorem p13841x5_6 : Sum (page 13841) 160 32 2327 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13841x6_7 : Sum (page 13841) 192 8 24065 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13841x5_7 : Sum (page 13841) 160 40 26392 := join (a:=160) (n:=32) (m:=8) (z:=2327) (w:=24065) p13841x5_6 p13841x6_7
private theorem p13841x3_7 : Sum (page 13841) 96 104 82191 := join (a:=96) (n:=64) (m:=40) (z:=55799) (w:=26392) p13841x3_5 p13841x5_7
private theorem p13841x0_7 : Sum (page 13841) 0 200 26560 := join (a:=0) (n:=96) (m:=104) (z:=(-55631)) (w:=82191) p13841x0_3 p13841x3_7
private theorem r13841 : Mixed 13841 13842 := rect_one (certify (K:=352) (blocks:=200) (s:=(-2271)) (t:=26560) (by decide +kernel) s13841x0_2 p13841x0_7 (by decide +kernel))
private theorem g13841 : Mixed 13842 13859 := from_sparse (skip_interval (n:=17) (w:=0x2018800a02038102602058207a0201810da02) (by decide +kernel))
private theorem s13859x0_1 : Sum (candidate 13859) 1 192 1365 := checked (by decide +kernel)
private theorem s13859x1_2 : Sum (candidate 13859) 193 160 (-3722) := checked (by decide +kernel)
private theorem s13859x0_2 : Sum (candidate 13859) 1 352 (-2357) := join (a:=1) (n:=192) (m:=160) (z:=1365) (w:=(-3722)) s13859x0_1 s13859x1_2
private theorem p13859x0_1 : Sum (page 13859) 0 32 66424 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13859x1_2 : Sum (page 13859) 32 32 (-53565) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13859x2_3 : Sum (page 13859) 64 32 (-68333) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13859x1_3 : Sum (page 13859) 32 64 (-121898) := join (a:=32) (n:=32) (m:=32) (z:=(-53565)) (w:=(-68333)) p13859x1_2 p13859x2_3
private theorem p13859x0_3 : Sum (page 13859) 0 96 (-55474) := join (a:=0) (n:=32) (m:=64) (z:=66424) (w:=(-121898)) p13859x0_1 p13859x1_3
private theorem p13859x3_4 : Sum (page 13859) 96 32 48519 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13859x4_5 : Sum (page 13859) 128 32 7235 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13859x3_5 : Sum (page 13859) 96 64 55754 := join (a:=96) (n:=32) (m:=32) (z:=48519) (w:=7235) p13859x3_4 p13859x4_5
private theorem p13859x5_6 : Sum (page 13859) 160 32 2299 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13859x6_7 : Sum (page 13859) 192 8 24067 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13859x5_7 : Sum (page 13859) 160 40 26366 := join (a:=160) (n:=32) (m:=8) (z:=2299) (w:=24067) p13859x5_6 p13859x6_7
private theorem p13859x3_7 : Sum (page 13859) 96 104 82120 := join (a:=96) (n:=64) (m:=40) (z:=55754) (w:=26366) p13859x3_5 p13859x5_7
private theorem p13859x0_7 : Sum (page 13859) 0 200 26646 := join (a:=0) (n:=96) (m:=104) (z:=(-55474)) (w:=82120) p13859x0_3 p13859x3_7
private theorem r13859 : Mixed 13859 13860 := rect_one (certify (K:=352) (blocks:=200) (s:=(-2357)) (t:=26646) (by decide +kernel) s13859x0_2 p13859x0_7 (by decide +kernel))
private theorem g13859 : Mixed 13860 13873 := from_sparse (skip_interval (n:=13) (w:=0x10058081204188080a0801808a604) (by decide +kernel))
private theorem s13873x0_1 : Sum (candidate 13873) 1 192 1201 := checked (by decide +kernel)
private theorem s13873x1_2 : Sum (candidate 13873) 193 161 (-3519) := checked (by decide +kernel)
private theorem s13873x0_2 : Sum (candidate 13873) 1 353 (-2318) := join (a:=1) (n:=192) (m:=161) (z:=1201) (w:=(-3519)) s13873x0_1 s13873x1_2
private theorem p13873x0_1 : Sum (page 13873) 0 32 66415 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13873x1_2 : Sum (page 13873) 32 32 (-53459) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13873x2_3 : Sum (page 13873) 64 32 (-68327) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13873x1_3 : Sum (page 13873) 32 64 (-121786) := join (a:=32) (n:=32) (m:=32) (z:=(-53459)) (w:=(-68327)) p13873x1_2 p13873x2_3
private theorem p13873x0_3 : Sum (page 13873) 0 96 (-55371) := join (a:=0) (n:=32) (m:=64) (z:=66415) (w:=(-121786)) p13873x0_1 p13873x1_3
private theorem p13873x3_4 : Sum (page 13873) 96 32 48485 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13873x4_5 : Sum (page 13873) 128 32 7175 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13873x3_5 : Sum (page 13873) 96 64 55660 := join (a:=96) (n:=32) (m:=32) (z:=48485) (w:=7175) p13873x3_4 p13873x4_5
private theorem p13873x5_6 : Sum (page 13873) 160 32 2342 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13873x6_7 : Sum (page 13873) 192 7 14514 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13873x5_7 : Sum (page 13873) 160 39 16856 := join (a:=160) (n:=32) (m:=7) (z:=2342) (w:=14514) p13873x5_6 p13873x6_7
private theorem p13873x3_7 : Sum (page 13873) 96 103 72516 := join (a:=96) (n:=64) (m:=39) (z:=55660) (w:=16856) p13873x3_5 p13873x5_7
private theorem p13873x0_7 : Sum (page 13873) 0 199 17145 := join (a:=0) (n:=96) (m:=103) (z:=(-55371)) (w:=72516) p13873x0_3 p13873x3_7
private theorem r13873 : Mixed 13873 13874 := rect_one (certify (K:=353) (blocks:=199) (s:=(-2318)) (t:=17145) (by decide +kernel) s13873x0_2 p13873x0_7 (by decide +kernel))
private theorem g13873 : Mixed 13874 13877 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s13877x0_1 : Sum (candidate 13877) 1 192 1205 := checked (by decide +kernel)
private theorem s13877x1_2 : Sum (candidate 13877) 193 161 (-3414) := checked (by decide +kernel)
private theorem s13877x0_2 : Sum (candidate 13877) 1 353 (-2209) := join (a:=1) (n:=192) (m:=161) (z:=1205) (w:=(-3414)) s13877x0_1 s13877x1_2
private theorem p13877x0_1 : Sum (page 13877) 0 32 66375 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13877x1_2 : Sum (page 13877) 32 32 (-53521) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13877x2_3 : Sum (page 13877) 64 32 (-68268) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13877x1_3 : Sum (page 13877) 32 64 (-121789) := join (a:=32) (n:=32) (m:=32) (z:=(-53521)) (w:=(-68268)) p13877x1_2 p13877x2_3
private theorem p13877x0_3 : Sum (page 13877) 0 96 (-55414) := join (a:=0) (n:=32) (m:=64) (z:=66375) (w:=(-121789)) p13877x0_1 p13877x1_3
private theorem p13877x3_4 : Sum (page 13877) 96 32 48477 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13877x4_5 : Sum (page 13877) 128 32 7186 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13877x3_5 : Sum (page 13877) 96 64 55663 := join (a:=96) (n:=32) (m:=32) (z:=48477) (w:=7186) p13877x3_4 p13877x4_5
private theorem p13877x5_6 : Sum (page 13877) 160 32 2305 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13877x6_7 : Sum (page 13877) 192 7 14482 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13877x5_7 : Sum (page 13877) 160 39 16787 := join (a:=160) (n:=32) (m:=7) (z:=2305) (w:=14482) p13877x5_6 p13877x6_7
private theorem p13877x3_7 : Sum (page 13877) 96 103 72450 := join (a:=96) (n:=64) (m:=39) (z:=55663) (w:=16787) p13877x3_5 p13877x5_7
private theorem p13877x0_7 : Sum (page 13877) 0 199 17036 := join (a:=0) (n:=96) (m:=103) (z:=(-55414)) (w:=72450) p13877x0_3 p13877x3_7
private theorem r13877 : Mixed 13877 13878 := rect_one (certify (K:=353) (blocks:=199) (s:=(-2209)) (t:=17036) (by decide +kernel) s13877x0_2 p13877x0_7 (by decide +kernel))
private theorem g13877 : Mixed 13878 13879 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s13879x0_1 : Sum (candidate 13879) 1 192 1155 := checked (by decide +kernel)
private theorem s13879x1_2 : Sum (candidate 13879) 193 161 (-3486) := checked (by decide +kernel)
private theorem s13879x0_2 : Sum (candidate 13879) 1 353 (-2331) := join (a:=1) (n:=192) (m:=161) (z:=1155) (w:=(-3486)) s13879x0_1 s13879x1_2
private theorem p13879x0_1 : Sum (page 13879) 0 32 66362 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13879x1_2 : Sum (page 13879) 32 32 (-53490) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13879x2_3 : Sum (page 13879) 64 32 (-68307) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13879x1_3 : Sum (page 13879) 32 64 (-121797) := join (a:=32) (n:=32) (m:=32) (z:=(-53490)) (w:=(-68307)) p13879x1_2 p13879x2_3
private theorem p13879x0_3 : Sum (page 13879) 0 96 (-55435) := join (a:=0) (n:=32) (m:=64) (z:=66362) (w:=(-121797)) p13879x0_1 p13879x1_3
private theorem p13879x3_4 : Sum (page 13879) 96 32 48527 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13879x4_5 : Sum (page 13879) 128 32 7196 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13879x3_5 : Sum (page 13879) 96 64 55723 := join (a:=96) (n:=32) (m:=32) (z:=48527) (w:=7196) p13879x3_4 p13879x4_5
private theorem p13879x5_6 : Sum (page 13879) 160 32 2378 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13879x6_7 : Sum (page 13879) 192 7 14492 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13879x5_7 : Sum (page 13879) 160 39 16870 := join (a:=160) (n:=32) (m:=7) (z:=2378) (w:=14492) p13879x5_6 p13879x6_7
private theorem p13879x3_7 : Sum (page 13879) 96 103 72593 := join (a:=96) (n:=64) (m:=39) (z:=55723) (w:=16870) p13879x3_5 p13879x5_7
private theorem p13879x0_7 : Sum (page 13879) 0 199 17158 := join (a:=0) (n:=96) (m:=103) (z:=(-55435)) (w:=72593) p13879x0_3 p13879x3_7
private theorem r13879 : Mixed 13879 13880 := rect_one (certify (K:=353) (blocks:=199) (s:=(-2331)) (t:=17158) (by decide +kernel) s13879x0_2 p13879x0_7 (by decide +kernel))
private theorem g13879 : Mixed 13880 13883 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s13883x0_1 : Sum (candidate 13883) 1 192 1246 := checked (by decide +kernel)
private theorem s13883x1_2 : Sum (candidate 13883) 193 161 (-3471) := checked (by decide +kernel)
private theorem s13883x0_2 : Sum (candidate 13883) 1 353 (-2225) := join (a:=1) (n:=192) (m:=161) (z:=1246) (w:=(-3471)) s13883x0_1 s13883x1_2
private theorem p13883x0_1 : Sum (page 13883) 0 32 66326 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13883x1_2 : Sum (page 13883) 32 32 (-53423) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13883x2_3 : Sum (page 13883) 64 32 (-68296) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13883x1_3 : Sum (page 13883) 32 64 (-121719) := join (a:=32) (n:=32) (m:=32) (z:=(-53423)) (w:=(-68296)) p13883x1_2 p13883x2_3
private theorem p13883x0_3 : Sum (page 13883) 0 96 (-55393) := join (a:=0) (n:=32) (m:=64) (z:=66326) (w:=(-121719)) p13883x0_1 p13883x1_3
private theorem p13883x3_4 : Sum (page 13883) 96 32 48418 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13883x4_5 : Sum (page 13883) 128 32 7172 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13883x3_5 : Sum (page 13883) 96 64 55590 := join (a:=96) (n:=32) (m:=32) (z:=48418) (w:=7172) p13883x3_4 p13883x4_5
private theorem p13883x5_6 : Sum (page 13883) 160 32 2379 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13883x6_7 : Sum (page 13883) 192 7 14476 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13883x5_7 : Sum (page 13883) 160 39 16855 := join (a:=160) (n:=32) (m:=7) (z:=2379) (w:=14476) p13883x5_6 p13883x6_7
private theorem p13883x3_7 : Sum (page 13883) 96 103 72445 := join (a:=96) (n:=64) (m:=39) (z:=55590) (w:=16855) p13883x3_5 p13883x5_7
private theorem p13883x0_7 : Sum (page 13883) 0 199 17052 := join (a:=0) (n:=96) (m:=103) (z:=(-55393)) (w:=72445) p13883x0_3 p13883x3_7
private theorem r13883 : Mixed 13883 13884 := rect_one (certify (K:=353) (blocks:=199) (s:=(-2225)) (t:=17052) (by decide +kernel) s13883x0_2 p13883x0_7 (by decide +kernel))
private theorem g13883 : Mixed 13884 13901 := from_sparse (skip_interval (n:=17) (w:=0x4018081a080280806040e8082240048080a04) (by decide +kernel))
private theorem s13901x0_1 : Sum (candidate 13901) 1 192 1115 := checked (by decide +kernel)
private theorem s13901x1_2 : Sum (candidate 13901) 193 161 (-3393) := checked (by decide +kernel)
private theorem s13901x0_2 : Sum (candidate 13901) 1 353 (-2278) := join (a:=1) (n:=192) (m:=161) (z:=1115) (w:=(-3393)) s13901x0_1 s13901x1_2
private theorem p13901x0_1 : Sum (page 13901) 0 32 66318 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13901x1_2 : Sum (page 13901) 32 32 (-53401) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13901x2_3 : Sum (page 13901) 64 32 (-68237) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13901x1_3 : Sum (page 13901) 32 64 (-121638) := join (a:=32) (n:=32) (m:=32) (z:=(-53401)) (w:=(-68237)) p13901x1_2 p13901x2_3
private theorem p13901x0_3 : Sum (page 13901) 0 96 (-55320) := join (a:=0) (n:=32) (m:=64) (z:=66318) (w:=(-121638)) p13901x0_1 p13901x1_3
private theorem p13901x3_4 : Sum (page 13901) 96 32 48445 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13901x4_5 : Sum (page 13901) 128 32 7194 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13901x3_5 : Sum (page 13901) 96 64 55639 := join (a:=96) (n:=32) (m:=32) (z:=48445) (w:=7194) p13901x3_4 p13901x4_5
private theorem p13901x5_6 : Sum (page 13901) 160 32 2277 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13901x6_7 : Sum (page 13901) 192 7 14509 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13901x5_7 : Sum (page 13901) 160 39 16786 := join (a:=160) (n:=32) (m:=7) (z:=2277) (w:=14509) p13901x5_6 p13901x6_7
private theorem p13901x3_7 : Sum (page 13901) 96 103 72425 := join (a:=96) (n:=64) (m:=39) (z:=55639) (w:=16786) p13901x3_5 p13901x5_7
private theorem p13901x0_7 : Sum (page 13901) 0 199 17105 := join (a:=0) (n:=96) (m:=103) (z:=(-55320)) (w:=72425) p13901x0_3 p13901x3_7
private theorem r13901 : Mixed 13901 13902 := rect_one (certify (K:=353) (blocks:=199) (s:=(-2278)) (t:=17105) (by decide +kernel) s13901x0_2 p13901x0_7 (by decide +kernel))
private theorem g13901 : Mixed 13902 13903 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s13903x0_1 : Sum (candidate 13903) 1 192 1074 := checked (by decide +kernel)
private theorem s13903x1_2 : Sum (candidate 13903) 193 160 (-3374) := checked (by decide +kernel)
private theorem s13903x0_2 : Sum (candidate 13903) 1 352 (-2300) := join (a:=1) (n:=192) (m:=160) (z:=1074) (w:=(-3374)) s13903x0_1 s13903x1_2
private theorem p13903x0_1 : Sum (page 13903) 0 32 66260 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13903x1_2 : Sum (page 13903) 32 32 (-53385) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13903x2_3 : Sum (page 13903) 64 32 (-68212) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13903x1_3 : Sum (page 13903) 32 64 (-121597) := join (a:=32) (n:=32) (m:=32) (z:=(-53385)) (w:=(-68212)) p13903x1_2 p13903x2_3
private theorem p13903x0_3 : Sum (page 13903) 0 96 (-55337) := join (a:=0) (n:=32) (m:=64) (z:=66260) (w:=(-121597)) p13903x0_1 p13903x1_3
private theorem p13903x3_4 : Sum (page 13903) 96 32 48397 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13903x4_5 : Sum (page 13903) 128 32 7179 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13903x3_5 : Sum (page 13903) 96 64 55576 := join (a:=96) (n:=32) (m:=32) (z:=48397) (w:=7179) p13903x3_4 p13903x4_5
private theorem p13903x5_6 : Sum (page 13903) 160 32 2328 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13903x6_7 : Sum (page 13903) 192 7 14518 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13903x5_7 : Sum (page 13903) 160 39 16846 := join (a:=160) (n:=32) (m:=7) (z:=2328) (w:=14518) p13903x5_6 p13903x6_7
private theorem p13903x3_7 : Sum (page 13903) 96 103 72422 := join (a:=96) (n:=64) (m:=39) (z:=55576) (w:=16846) p13903x3_5 p13903x5_7
private theorem p13903x0_7 : Sum (page 13903) 0 199 17085 := join (a:=0) (n:=96) (m:=103) (z:=(-55337)) (w:=72422) p13903x0_3 p13903x3_7
private theorem r13903 : Mixed 13903 13904 := rect_one (certify (K:=352) (blocks:=199) (s:=(-2300)) (t:=17085) (by decide +kernel) s13903x0_2 p13903x0_7 (by decide +kernel))
private theorem g13903 : Mixed 13904 13907 := from_sparse (skip_interval (n:=3) (w:=0x83610) (by decide +kernel))
private theorem s13907x0_1 : Sum (candidate 13907) 1 192 1164 := checked (by decide +kernel)
private theorem s13907x1_2 : Sum (candidate 13907) 193 160 (-3397) := checked (by decide +kernel)
private theorem s13907x0_2 : Sum (candidate 13907) 1 352 (-2233) := join (a:=1) (n:=192) (m:=160) (z:=1164) (w:=(-3397)) s13907x0_1 s13907x1_2
private theorem p13907x0_1 : Sum (page 13907) 0 32 66246 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13907x1_2 : Sum (page 13907) 32 32 (-53423) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13907x2_3 : Sum (page 13907) 64 32 (-68155) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13907x1_3 : Sum (page 13907) 32 64 (-121578) := join (a:=32) (n:=32) (m:=32) (z:=(-53423)) (w:=(-68155)) p13907x1_2 p13907x2_3
private theorem p13907x0_3 : Sum (page 13907) 0 96 (-55332) := join (a:=0) (n:=32) (m:=64) (z:=66246) (w:=(-121578)) p13907x0_1 p13907x1_3
private theorem p13907x3_4 : Sum (page 13907) 96 32 48316 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13907x4_5 : Sum (page 13907) 128 32 7192 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13907x3_5 : Sum (page 13907) 96 64 55508 := join (a:=96) (n:=32) (m:=32) (z:=48316) (w:=7192) p13907x3_4 p13907x4_5
private theorem p13907x5_6 : Sum (page 13907) 160 32 2354 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13907x6_7 : Sum (page 13907) 192 7 14488 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13907x5_7 : Sum (page 13907) 160 39 16842 := join (a:=160) (n:=32) (m:=7) (z:=2354) (w:=14488) p13907x5_6 p13907x6_7
private theorem p13907x3_7 : Sum (page 13907) 96 103 72350 := join (a:=96) (n:=64) (m:=39) (z:=55508) (w:=16842) p13907x3_5 p13907x5_7
private theorem p13907x0_7 : Sum (page 13907) 0 199 17018 := join (a:=0) (n:=96) (m:=103) (z:=(-55332)) (w:=72350) p13907x0_3 p13907x3_7
private theorem r13907 : Mixed 13907 13908 := rect_one (certify (K:=352) (blocks:=199) (s:=(-2233)) (t:=17018) (by decide +kernel) s13907x0_2 p13907x0_7 (by decide +kernel))
private theorem g13907 : Mixed 13908 13913 := from_sparse (skip_interval (n:=5) (w:=0x8018080e04) (by decide +kernel))
private theorem s13913x0_1 : Sum (candidate 13913) 1 192 1132 := checked (by decide +kernel)
private theorem s13913x1_2 : Sum (candidate 13913) 193 160 (-3370) := checked (by decide +kernel)
private theorem s13913x0_2 : Sum (candidate 13913) 1 352 (-2238) := join (a:=1) (n:=192) (m:=160) (z:=1132) (w:=(-3370)) s13913x0_1 s13913x1_2
private theorem p13913x0_1 : Sum (page 13913) 0 32 66216 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13913x1_2 : Sum (page 13913) 32 32 (-53328) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13913x2_3 : Sum (page 13913) 64 32 (-68114) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13913x1_3 : Sum (page 13913) 32 64 (-121442) := join (a:=32) (n:=32) (m:=32) (z:=(-53328)) (w:=(-68114)) p13913x1_2 p13913x2_3
private theorem p13913x0_3 : Sum (page 13913) 0 96 (-55226) := join (a:=0) (n:=32) (m:=64) (z:=66216) (w:=(-121442)) p13913x0_1 p13913x1_3
private theorem p13913x3_4 : Sum (page 13913) 96 32 48274 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13913x4_5 : Sum (page 13913) 128 32 7178 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13913x3_5 : Sum (page 13913) 96 64 55452 := join (a:=96) (n:=32) (m:=32) (z:=48274) (w:=7178) p13913x3_4 p13913x4_5
private theorem p13913x5_6 : Sum (page 13913) 160 32 2325 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13913x6_7 : Sum (page 13913) 192 7 14472 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13913x5_7 : Sum (page 13913) 160 39 16797 := join (a:=160) (n:=32) (m:=7) (z:=2325) (w:=14472) p13913x5_6 p13913x6_7
private theorem p13913x3_7 : Sum (page 13913) 96 103 72249 := join (a:=96) (n:=64) (m:=39) (z:=55452) (w:=16797) p13913x3_5 p13913x5_7
private theorem p13913x0_7 : Sum (page 13913) 0 199 17023 := join (a:=0) (n:=96) (m:=103) (z:=(-55226)) (w:=72249) p13913x0_3 p13913x3_7
private theorem r13913 : Mixed 13913 13914 := rect_one (certify (K:=352) (blocks:=199) (s:=(-2238)) (t:=17023) (by decide +kernel) s13913x0_2 p13913x0_7 (by decide +kernel))
private theorem g13913 : Mixed 13914 13921 := from_sparse (skip_interval (n:=7) (w:=0x803e02018100a02) (by decide +kernel))
private theorem s13921x0_1 : Sum (candidate 13921) 1 192 1377 := checked (by decide +kernel)
private theorem s13921x1_2 : Sum (candidate 13921) 193 160 (-3676) := checked (by decide +kernel)
private theorem s13921x0_2 : Sum (candidate 13921) 1 352 (-2299) := join (a:=1) (n:=192) (m:=160) (z:=1377) (w:=(-3676)) s13921x0_1 s13921x1_2
private theorem p13921x0_1 : Sum (page 13921) 0 32 66142 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13921x1_2 : Sum (page 13921) 32 32 (-53295) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13921x2_3 : Sum (page 13921) 64 32 (-68072) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13921x1_3 : Sum (page 13921) 32 64 (-121367) := join (a:=32) (n:=32) (m:=32) (z:=(-53295)) (w:=(-68072)) p13921x1_2 p13921x2_3
private theorem p13921x0_3 : Sum (page 13921) 0 96 (-55225) := join (a:=0) (n:=32) (m:=64) (z:=66142) (w:=(-121367)) p13921x0_1 p13921x1_3
private theorem p13921x3_4 : Sum (page 13921) 96 32 48378 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13921x4_5 : Sum (page 13921) 128 32 7130 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13921x3_5 : Sum (page 13921) 96 64 55508 := join (a:=96) (n:=32) (m:=32) (z:=48378) (w:=7130) p13921x3_4 p13921x4_5
private theorem p13921x5_6 : Sum (page 13921) 160 32 2364 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13921x6_7 : Sum (page 13921) 192 7 14437 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13921x5_7 : Sum (page 13921) 160 39 16801 := join (a:=160) (n:=32) (m:=7) (z:=2364) (w:=14437) p13921x5_6 p13921x6_7
private theorem p13921x3_7 : Sum (page 13921) 96 103 72309 := join (a:=96) (n:=64) (m:=39) (z:=55508) (w:=16801) p13921x3_5 p13921x5_7
private theorem p13921x0_7 : Sum (page 13921) 0 199 17084 := join (a:=0) (n:=96) (m:=103) (z:=(-55225)) (w:=72309) p13921x0_3 p13921x3_7
private theorem r13921 : Mixed 13921 13922 := rect_one (certify (K:=352) (blocks:=199) (s:=(-2299)) (t:=17084) (by decide +kernel) s13921x0_2 p13921x0_7 (by decide +kernel))
private theorem g13921 : Mixed 13922 13931 := from_sparse (skip_interval (n:=9) (w:=0x20182026020c8101202) (by decide +kernel))
private theorem s13931x0_1 : Sum (candidate 13931) 1 192 1512 := checked (by decide +kernel)
private theorem s13931x1_2 : Sum (candidate 13931) 193 160 (-3526) := checked (by decide +kernel)
private theorem s13931x0_2 : Sum (candidate 13931) 1 352 (-2014) := join (a:=1) (n:=192) (m:=160) (z:=1512) (w:=(-3526)) s13931x0_1 s13931x1_2
private theorem p13931x0_1 : Sum (page 13931) 0 32 66125 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13931x1_2 : Sum (page 13931) 32 32 (-53299) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13931x2_3 : Sum (page 13931) 64 32 (-68079) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13931x1_3 : Sum (page 13931) 32 64 (-121378) := join (a:=32) (n:=32) (m:=32) (z:=(-53299)) (w:=(-68079)) p13931x1_2 p13931x2_3
private theorem p13931x0_3 : Sum (page 13931) 0 96 (-55253) := join (a:=0) (n:=32) (m:=64) (z:=66125) (w:=(-121378)) p13931x0_1 p13931x1_3
private theorem p13931x3_4 : Sum (page 13931) 96 32 48165 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13931x4_5 : Sum (page 13931) 128 32 7183 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13931x3_5 : Sum (page 13931) 96 64 55348 := join (a:=96) (n:=32) (m:=32) (z:=48165) (w:=7183) p13931x3_4 p13931x4_5
private theorem p13931x5_6 : Sum (page 13931) 160 32 2252 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13931x6_7 : Sum (page 13931) 192 7 14452 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13931x5_7 : Sum (page 13931) 160 39 16704 := join (a:=160) (n:=32) (m:=7) (z:=2252) (w:=14452) p13931x5_6 p13931x6_7
private theorem p13931x3_7 : Sum (page 13931) 96 103 72052 := join (a:=96) (n:=64) (m:=39) (z:=55348) (w:=16704) p13931x3_5 p13931x5_7
private theorem p13931x0_7 : Sum (page 13931) 0 199 16799 := join (a:=0) (n:=96) (m:=103) (z:=(-55253)) (w:=72052) p13931x0_3 p13931x3_7
private theorem r13931 : Mixed 13931 13932 := rect_one (certify (K:=352) (blocks:=199) (s:=(-2014)) (t:=16799) (by decide +kernel) s13931x0_2 p13931x0_7 (by decide +kernel))
private theorem g13931 : Mixed 13932 13933 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s13933x0_1 : Sum (candidate 13933) 1 192 1310 := checked (by decide +kernel)
private theorem s13933x1_2 : Sum (candidate 13933) 193 160 (-3449) := checked (by decide +kernel)
private theorem s13933x0_2 : Sum (candidate 13933) 1 352 (-2139) := join (a:=1) (n:=192) (m:=160) (z:=1310) (w:=(-3449)) s13933x0_1 s13933x1_2
private theorem p13933x0_1 : Sum (page 13933) 0 32 66112 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13933x1_2 : Sum (page 13933) 32 32 (-53262) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13933x2_3 : Sum (page 13933) 64 32 (-67971) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13933x1_3 : Sum (page 13933) 32 64 (-121233) := join (a:=32) (n:=32) (m:=32) (z:=(-53262)) (w:=(-67971)) p13933x1_2 p13933x2_3
private theorem p13933x0_3 : Sum (page 13933) 0 96 (-55121) := join (a:=0) (n:=32) (m:=64) (z:=66112) (w:=(-121233)) p13933x0_1 p13933x1_3
private theorem p13933x3_4 : Sum (page 13933) 96 32 48151 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13933x4_5 : Sum (page 13933) 128 32 7192 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13933x3_5 : Sum (page 13933) 96 64 55343 := join (a:=96) (n:=32) (m:=32) (z:=48151) (w:=7192) p13933x3_4 p13933x4_5
private theorem p13933x5_6 : Sum (page 13933) 160 32 2236 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13933x6_7 : Sum (page 13933) 192 7 14466 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13933x5_7 : Sum (page 13933) 160 39 16702 := join (a:=160) (n:=32) (m:=7) (z:=2236) (w:=14466) p13933x5_6 p13933x6_7
private theorem p13933x3_7 : Sum (page 13933) 96 103 72045 := join (a:=96) (n:=64) (m:=39) (z:=55343) (w:=16702) p13933x3_5 p13933x5_7
private theorem p13933x0_7 : Sum (page 13933) 0 199 16924 := join (a:=0) (n:=96) (m:=103) (z:=(-55121)) (w:=72045) p13933x0_3 p13933x3_7
private theorem r13933 : Mixed 13933 13934 := rect_one (certify (K:=352) (blocks:=199) (s:=(-2139)) (t:=16924) (by decide +kernel) s13933x0_2 p13933x0_7 (by decide +kernel))
private theorem g13933 : Mixed 13934 13963 := from_sparse (skip_interval (n:=29) (w:=0x20b8203602088100a02019b40e02068100602028209202048106a02038400602) (by decide +kernel))
private theorem s13963x0_1 : Sum (candidate 13963) 1 192 1127 := checked (by decide +kernel)
private theorem s13963x1_2 : Sum (candidate 13963) 193 159 (-3379) := checked (by decide +kernel)
private theorem s13963x0_2 : Sum (candidate 13963) 1 351 (-2252) := join (a:=1) (n:=192) (m:=159) (z:=1127) (w:=(-3379)) s13963x0_1 s13963x1_2
private theorem p13963x0_1 : Sum (page 13963) 0 32 65957 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13963x1_2 : Sum (page 13963) 32 32 (-53164) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13963x2_3 : Sum (page 13963) 64 32 (-67864) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13963x1_3 : Sum (page 13963) 32 64 (-121028) := join (a:=32) (n:=32) (m:=32) (z:=(-53164)) (w:=(-67864)) p13963x1_2 p13963x2_3
private theorem p13963x0_3 : Sum (page 13963) 0 96 (-55071) := join (a:=0) (n:=32) (m:=64) (z:=65957) (w:=(-121028)) p13963x0_1 p13963x1_3
private theorem p13963x3_4 : Sum (page 13963) 96 32 48212 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13963x4_5 : Sum (page 13963) 128 32 7154 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13963x3_5 : Sum (page 13963) 96 64 55366 := join (a:=96) (n:=32) (m:=32) (z:=48212) (w:=7154) p13963x3_4 p13963x4_5
private theorem p13963x5_6 : Sum (page 13963) 160 32 2297 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13963x6_7 : Sum (page 13963) 192 7 14403 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13963x5_7 : Sum (page 13963) 160 39 16700 := join (a:=160) (n:=32) (m:=7) (z:=2297) (w:=14403) p13963x5_6 p13963x6_7
private theorem p13963x3_7 : Sum (page 13963) 96 103 72066 := join (a:=96) (n:=64) (m:=39) (z:=55366) (w:=16700) p13963x3_5 p13963x5_7
private theorem p13963x0_7 : Sum (page 13963) 0 199 16995 := join (a:=0) (n:=96) (m:=103) (z:=(-55071)) (w:=72066) p13963x0_3 p13963x3_7
private theorem r13963 : Mixed 13963 13964 := rect_one (certify (K:=351) (blocks:=199) (s:=(-2252)) (t:=16995) (by decide +kernel) s13963x0_2 p13963x0_7 (by decide +kernel))
private theorem g13963 : Mixed 13964 13967 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s13967x0_1 : Sum (candidate 13967) 1 192 1219 := checked (by decide +kernel)
private theorem s13967x1_2 : Sum (candidate 13967) 193 159 (-3404) := checked (by decide +kernel)
private theorem s13967x0_2 : Sum (candidate 13967) 1 351 (-2185) := join (a:=1) (n:=192) (m:=159) (z:=1219) (w:=(-3404)) s13967x0_1 s13967x1_2
private theorem p13967x0_1 : Sum (page 13967) 0 32 65950 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13967x1_2 : Sum (page 13967) 32 32 (-53110) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13967x2_3 : Sum (page 13967) 64 32 (-67806) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13967x1_3 : Sum (page 13967) 32 64 (-120916) := join (a:=32) (n:=32) (m:=32) (z:=(-53110)) (w:=(-67806)) p13967x1_2 p13967x2_3
private theorem p13967x0_3 : Sum (page 13967) 0 96 (-54966) := join (a:=0) (n:=32) (m:=64) (z:=65950) (w:=(-120916)) p13967x0_1 p13967x1_3
private theorem p13967x3_4 : Sum (page 13967) 96 32 48129 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13967x4_5 : Sum (page 13967) 128 32 7132 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13967x3_5 : Sum (page 13967) 96 64 55261 := join (a:=96) (n:=32) (m:=32) (z:=48129) (w:=7132) p13967x3_4 p13967x4_5
private theorem p13967x5_6 : Sum (page 13967) 160 32 2230 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13967x6_7 : Sum (page 13967) 192 7 14403 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13967x5_7 : Sum (page 13967) 160 39 16633 := join (a:=160) (n:=32) (m:=7) (z:=2230) (w:=14403) p13967x5_6 p13967x6_7
private theorem p13967x3_7 : Sum (page 13967) 96 103 71894 := join (a:=96) (n:=64) (m:=39) (z:=55261) (w:=16633) p13967x3_5 p13967x5_7
private theorem p13967x0_7 : Sum (page 13967) 0 199 16928 := join (a:=0) (n:=96) (m:=103) (z:=(-54966)) (w:=71894) p13967x0_3 p13967x3_7
private theorem r13967 : Mixed 13967 13968 := rect_one (certify (K:=351) (blocks:=199) (s:=(-2185)) (t:=16928) (by decide +kernel) s13967x0_2 p13967x0_7 (by decide +kernel))
private theorem g13967 : Mixed 13968 13997 := from_sparse (skip_interval (n:=29) (w:=0x4048080e08088080604238080a200180816040380812080c808b204018087a10) (by decide +kernel))
private theorem s13997x0_1 : Sum (candidate 13997) 1 192 1251 := checked (by decide +kernel)
private theorem s13997x1_2 : Sum (candidate 13997) 193 158 (-3444) := checked (by decide +kernel)
private theorem s13997x0_2 : Sum (candidate 13997) 1 350 (-2193) := join (a:=1) (n:=192) (m:=158) (z:=1251) (w:=(-3444)) s13997x0_1 s13997x1_2
private theorem p13997x0_1 : Sum (page 13997) 0 32 65804 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13997x1_2 : Sum (page 13997) 32 32 (-53059) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13997x2_3 : Sum (page 13997) 64 32 (-67683) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13997x1_3 : Sum (page 13997) 32 64 (-120742) := join (a:=32) (n:=32) (m:=32) (z:=(-53059)) (w:=(-67683)) p13997x1_2 p13997x2_3
private theorem p13997x0_3 : Sum (page 13997) 0 96 (-54938) := join (a:=0) (n:=32) (m:=64) (z:=65804) (w:=(-120742)) p13997x0_1 p13997x1_3
private theorem p13997x3_4 : Sum (page 13997) 96 32 47985 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13997x4_5 : Sum (page 13997) 128 32 7152 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13997x3_5 : Sum (page 13997) 96 64 55137 := join (a:=96) (n:=32) (m:=32) (z:=47985) (w:=7152) p13997x3_4 p13997x4_5
private theorem p13997x5_6 : Sum (page 13997) 160 32 2323 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13997x6_7 : Sum (page 13997) 192 7 14372 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13997x5_7 : Sum (page 13997) 160 39 16695 := join (a:=160) (n:=32) (m:=7) (z:=2323) (w:=14372) p13997x5_6 p13997x6_7
private theorem p13997x3_7 : Sum (page 13997) 96 103 71832 := join (a:=96) (n:=64) (m:=39) (z:=55137) (w:=16695) p13997x3_5 p13997x5_7
private theorem p13997x0_7 : Sum (page 13997) 0 199 16894 := join (a:=0) (n:=96) (m:=103) (z:=(-54938)) (w:=71832) p13997x0_3 p13997x3_7
private theorem r13997 : Mixed 13997 13998 := rect_one (certify (K:=350) (blocks:=199) (s:=(-2193)) (t:=16894) (by decide +kernel) s13997x0_2 p13997x0_7 (by decide +kernel))
private theorem g13997 : Mixed 13998 13999 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s13999x0_1 : Sum (candidate 13999) 1 192 1262 := checked (by decide +kernel)
private theorem s13999x1_2 : Sum (candidate 13999) 193 158 (-3394) := checked (by decide +kernel)
private theorem s13999x0_2 : Sum (candidate 13999) 1 350 (-2132) := join (a:=1) (n:=192) (m:=158) (z:=1262) (w:=(-3394)) s13999x0_1 s13999x1_2
private theorem p13999x0_1 : Sum (page 13999) 0 32 65809 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13999x1_2 : Sum (page 13999) 32 32 (-53088) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13999x2_3 : Sum (page 13999) 64 32 (-67709) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13999x1_3 : Sum (page 13999) 32 64 (-120797) := join (a:=32) (n:=32) (m:=32) (z:=(-53088)) (w:=(-67709)) p13999x1_2 p13999x2_3
private theorem p13999x0_3 : Sum (page 13999) 0 96 (-54988) := join (a:=0) (n:=32) (m:=64) (z:=65809) (w:=(-120797)) p13999x0_1 p13999x1_3
private theorem p13999x3_4 : Sum (page 13999) 96 32 48014 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13999x4_5 : Sum (page 13999) 128 32 7120 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13999x3_5 : Sum (page 13999) 96 64 55134 := join (a:=96) (n:=32) (m:=32) (z:=48014) (w:=7120) p13999x3_4 p13999x4_5
private theorem p13999x5_6 : Sum (page 13999) 160 32 2315 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13999x6_7 : Sum (page 13999) 192 7 14372 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p13999x5_7 : Sum (page 13999) 160 39 16687 := join (a:=160) (n:=32) (m:=7) (z:=2315) (w:=14372) p13999x5_6 p13999x6_7
private theorem p13999x3_7 : Sum (page 13999) 96 103 71821 := join (a:=96) (n:=64) (m:=39) (z:=55134) (w:=16687) p13999x3_5 p13999x5_7
private theorem p13999x0_7 : Sum (page 13999) 0 199 16833 := join (a:=0) (n:=96) (m:=103) (z:=(-54988)) (w:=71821) p13999x0_3 p13999x3_7
private theorem r13999 : Mixed 13999 14000 := rect_one (certify (K:=350) (blocks:=199) (s:=(-2132)) (t:=16833) (by decide +kernel) s13999x0_2 p13999x0_7 (by decide +kernel))
private theorem g13999 : Mixed 14000 14009 := from_sparse (skip_interval (n:=9) (w:=0x8018080a04058080610) (by decide +kernel))
private theorem s14009x0_1 : Sum (candidate 14009) 1 192 1224 := checked (by decide +kernel)
private theorem s14009x1_2 : Sum (candidate 14009) 193 160 (-3395) := checked (by decide +kernel)
private theorem s14009x0_2 : Sum (candidate 14009) 1 352 (-2171) := join (a:=1) (n:=192) (m:=160) (z:=1224) (w:=(-3395)) s14009x0_1 s14009x1_2
private theorem p14009x0_1 : Sum (page 14009) 0 32 65718 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14009x1_2 : Sum (page 14009) 32 32 (-52935) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14009x2_3 : Sum (page 14009) 64 32 (-67667) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14009x1_3 : Sum (page 14009) 32 64 (-120602) := join (a:=32) (n:=32) (m:=32) (z:=(-52935)) (w:=(-67667)) p14009x1_2 p14009x2_3
private theorem p14009x0_3 : Sum (page 14009) 0 96 (-54884) := join (a:=0) (n:=32) (m:=64) (z:=65718) (w:=(-120602)) p14009x0_1 p14009x1_3
private theorem p14009x3_4 : Sum (page 14009) 96 32 48061 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14009x4_5 : Sum (page 14009) 128 32 7088 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14009x3_5 : Sum (page 14009) 96 64 55149 := join (a:=96) (n:=32) (m:=32) (z:=48061) (w:=7088) p14009x3_4 p14009x4_5
private theorem p14009x5_6 : Sum (page 14009) 160 32 2286 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14009x6_7 : Sum (page 14009) 192 6 4549 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14009x5_7 : Sum (page 14009) 160 38 6835 := join (a:=160) (n:=32) (m:=6) (z:=2286) (w:=4549) p14009x5_6 p14009x6_7
private theorem p14009x3_7 : Sum (page 14009) 96 102 61984 := join (a:=96) (n:=64) (m:=38) (z:=55149) (w:=6835) p14009x3_5 p14009x5_7
private theorem p14009x0_7 : Sum (page 14009) 0 198 7100 := join (a:=0) (n:=96) (m:=102) (z:=(-54884)) (w:=61984) p14009x0_3 p14009x3_7
private theorem r14009 : Mixed 14009 14010 := rect_one (certify (K:=352) (blocks:=198) (s:=(-2171)) (t:=7100) (by decide +kernel) s14009x0_2 p14009x0_7 (by decide +kernel))
private theorem g14009 : Mixed 14010 14011 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s14011x0_1 : Sum (candidate 14011) 1 192 1247 := checked (by decide +kernel)
private theorem s14011x1_2 : Sum (candidate 14011) 193 160 (-3372) := checked (by decide +kernel)
private theorem s14011x0_2 : Sum (candidate 14011) 1 352 (-2125) := join (a:=1) (n:=192) (m:=160) (z:=1247) (w:=(-3372)) s14011x0_1 s14011x1_2
private theorem p14011x0_1 : Sum (page 14011) 0 32 65774 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14011x1_2 : Sum (page 14011) 32 32 (-53005) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14011x2_3 : Sum (page 14011) 64 32 (-67659) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14011x1_3 : Sum (page 14011) 32 64 (-120664) := join (a:=32) (n:=32) (m:=32) (z:=(-53005)) (w:=(-67659)) p14011x1_2 p14011x2_3
private theorem p14011x0_3 : Sum (page 14011) 0 96 (-54890) := join (a:=0) (n:=32) (m:=64) (z:=65774) (w:=(-120664)) p14011x0_1 p14011x1_3
private theorem p14011x3_4 : Sum (page 14011) 96 32 48065 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14011x4_5 : Sum (page 14011) 128 32 7040 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14011x3_5 : Sum (page 14011) 96 64 55105 := join (a:=96) (n:=32) (m:=32) (z:=48065) (w:=7040) p14011x3_4 p14011x4_5
private theorem p14011x5_6 : Sum (page 14011) 160 32 2282 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14011x6_7 : Sum (page 14011) 192 6 4557 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14011x5_7 : Sum (page 14011) 160 38 6839 := join (a:=160) (n:=32) (m:=6) (z:=2282) (w:=4557) p14011x5_6 p14011x6_7
private theorem p14011x3_7 : Sum (page 14011) 96 102 61944 := join (a:=96) (n:=64) (m:=38) (z:=55105) (w:=6839) p14011x3_5 p14011x5_7
private theorem p14011x0_7 : Sum (page 14011) 0 198 7054 := join (a:=0) (n:=96) (m:=102) (z:=(-54890)) (w:=61944) p14011x0_3 p14011x3_7
private theorem r14011 : Mixed 14011 14012 := rect_one (certify (K:=352) (blocks:=198) (s:=(-2125)) (t:=7054) (by decide +kernel) s14011x0_2 p14011x0_7 (by decide +kernel))
private theorem g14011 : Mixed 14012 14029 := from_sparse (skip_interval (n:=17) (w:=0x4298080608128080e0401808d64002808a204) (by decide +kernel))
private theorem s14029x0_1 : Sum (candidate 14029) 1 192 1155 := checked (by decide +kernel)
private theorem s14029x1_2 : Sum (candidate 14029) 193 159 (-3372) := checked (by decide +kernel)
private theorem s14029x0_2 : Sum (candidate 14029) 1 351 (-2217) := join (a:=1) (n:=192) (m:=159) (z:=1155) (w:=(-3372)) s14029x0_1 s14029x1_2
private theorem p14029x0_1 : Sum (page 14029) 0 32 65682 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14029x1_2 : Sum (page 14029) 32 32 (-52892) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14029x2_3 : Sum (page 14029) 64 32 (-67622) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14029x1_3 : Sum (page 14029) 32 64 (-120514) := join (a:=32) (n:=32) (m:=32) (z:=(-52892)) (w:=(-67622)) p14029x1_2 p14029x2_3
private theorem p14029x0_3 : Sum (page 14029) 0 96 (-54832) := join (a:=0) (n:=32) (m:=64) (z:=65682) (w:=(-120514)) p14029x0_1 p14029x1_3
private theorem p14029x3_4 : Sum (page 14029) 96 32 47897 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14029x4_5 : Sum (page 14029) 128 32 7147 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14029x3_5 : Sum (page 14029) 96 64 55044 := join (a:=96) (n:=32) (m:=32) (z:=47897) (w:=7147) p14029x3_4 p14029x4_5
private theorem p14029x5_6 : Sum (page 14029) 160 32 2369 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14029x6_7 : Sum (page 14029) 192 6 4551 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14029x5_7 : Sum (page 14029) 160 38 6920 := join (a:=160) (n:=32) (m:=6) (z:=2369) (w:=4551) p14029x5_6 p14029x6_7
private theorem p14029x3_7 : Sum (page 14029) 96 102 61964 := join (a:=96) (n:=64) (m:=38) (z:=55044) (w:=6920) p14029x3_5 p14029x5_7
private theorem p14029x0_7 : Sum (page 14029) 0 198 7132 := join (a:=0) (n:=96) (m:=102) (z:=(-54832)) (w:=61964) p14029x0_3 p14029x3_7
private theorem r14029 : Mixed 14029 14030 := rect_one (certify (K:=351) (blocks:=198) (s:=(-2217)) (t:=7132) (by decide +kernel) s14029x0_2 p14029x0_7 (by decide +kernel))
private theorem g14029 : Mixed 14030 14033 := from_sparse (skip_interval (n:=3) (w:=0x401202) (by decide +kernel))
private theorem s14033x0_1 : Sum (candidate 14033) 1 192 1191 := checked (by decide +kernel)
private theorem s14033x1_2 : Sum (candidate 14033) 193 159 (-3269) := checked (by decide +kernel)
private theorem s14033x0_2 : Sum (candidate 14033) 1 351 (-2078) := join (a:=1) (n:=192) (m:=159) (z:=1191) (w:=(-3269)) s14033x0_1 s14033x1_2
private theorem p14033x0_1 : Sum (page 14033) 0 32 65637 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14033x1_2 : Sum (page 14033) 32 32 (-52954) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14033x2_3 : Sum (page 14033) 64 32 (-67538) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14033x1_3 : Sum (page 14033) 32 64 (-120492) := join (a:=32) (n:=32) (m:=32) (z:=(-52954)) (w:=(-67538)) p14033x1_2 p14033x2_3
private theorem p14033x0_3 : Sum (page 14033) 0 96 (-54855) := join (a:=0) (n:=32) (m:=64) (z:=65637) (w:=(-120492)) p14033x0_1 p14033x1_3
private theorem p14033x3_4 : Sum (page 14033) 96 32 47928 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14033x4_5 : Sum (page 14033) 128 32 7142 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14033x3_5 : Sum (page 14033) 96 64 55070 := join (a:=96) (n:=32) (m:=32) (z:=47928) (w:=7142) p14033x3_4 p14033x4_5
private theorem p14033x5_6 : Sum (page 14033) 160 32 2256 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14033x6_7 : Sum (page 14033) 192 6 4522 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14033x5_7 : Sum (page 14033) 160 38 6778 := join (a:=160) (n:=32) (m:=6) (z:=2256) (w:=4522) p14033x5_6 p14033x6_7
private theorem p14033x3_7 : Sum (page 14033) 96 102 61848 := join (a:=96) (n:=64) (m:=38) (z:=55070) (w:=6778) p14033x3_5 p14033x5_7
private theorem p14033x0_7 : Sum (page 14033) 0 198 6993 := join (a:=0) (n:=96) (m:=102) (z:=(-54855)) (w:=61848) p14033x0_3 p14033x3_7
private theorem r14033 : Mixed 14033 14034 := rect_one (certify (K:=351) (blocks:=198) (s:=(-2078)) (t:=6993) (by decide +kernel) s14033x0_2 p14033x0_7 (by decide +kernel))
private theorem g14033 : Mixed 14034 14051 := from_sparse (skip_interval (n:=17) (w:=0x204880160202810060209820ca02018100a02) (by decide +kernel))
private theorem s14051x0_1 : Sum (candidate 14051) 1 192 1102 := checked (by decide +kernel)
private theorem s14051x1_2 : Sum (candidate 14051) 193 159 (-3298) := checked (by decide +kernel)
private theorem s14051x0_2 : Sum (candidate 14051) 1 351 (-2196) := join (a:=1) (n:=192) (m:=159) (z:=1102) (w:=(-3298)) s14051x0_1 s14051x1_2
private theorem p14051x0_1 : Sum (page 14051) 0 32 65545 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14051x1_2 : Sum (page 14051) 32 32 (-52825) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14051x2_3 : Sum (page 14051) 64 32 (-67417) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14051x1_3 : Sum (page 14051) 32 64 (-120242) := join (a:=32) (n:=32) (m:=32) (z:=(-52825)) (w:=(-67417)) p14051x1_2 p14051x2_3
private theorem p14051x0_3 : Sum (page 14051) 0 96 (-54697) := join (a:=0) (n:=32) (m:=64) (z:=65545) (w:=(-120242)) p14051x0_1 p14051x1_3
private theorem p14051x3_4 : Sum (page 14051) 96 32 47846 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14051x4_5 : Sum (page 14051) 128 32 7120 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14051x3_5 : Sum (page 14051) 96 64 54966 := join (a:=96) (n:=32) (m:=32) (z:=47846) (w:=7120) p14051x3_4 p14051x4_5
private theorem p14051x5_6 : Sum (page 14051) 160 32 2291 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14051x6_7 : Sum (page 14051) 192 6 4551 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14051x5_7 : Sum (page 14051) 160 38 6842 := join (a:=160) (n:=32) (m:=6) (z:=2291) (w:=4551) p14051x5_6 p14051x6_7
private theorem p14051x3_7 : Sum (page 14051) 96 102 61808 := join (a:=96) (n:=64) (m:=38) (z:=54966) (w:=6842) p14051x3_5 p14051x5_7
private theorem p14051x0_7 : Sum (page 14051) 0 198 7111 := join (a:=0) (n:=96) (m:=102) (z:=(-54697)) (w:=61808) p14051x0_3 p14051x3_7
private theorem r14051 : Mixed 14051 14052 := rect_one (certify (K:=351) (blocks:=198) (s:=(-2196)) (t:=7111) (by decide +kernel) s14051x0_2 p14051x0_7 (by decide +kernel))
private theorem g14051 : Mixed 14052 14057 := from_sparse (skip_interval (n:=5) (w:=0x8018081a04) (by decide +kernel))
private theorem s14057x0_1 : Sum (candidate 14057) 1 192 1018 := checked (by decide +kernel)
private theorem s14057x1_2 : Sum (candidate 14057) 193 158 (-3319) := checked (by decide +kernel)
private theorem s14057x0_2 : Sum (candidate 14057) 1 350 (-2301) := join (a:=1) (n:=192) (m:=158) (z:=1018) (w:=(-3319)) s14057x0_1 s14057x1_2
private theorem p14057x0_1 : Sum (page 14057) 0 32 65503 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14057x1_2 : Sum (page 14057) 32 32 (-52743) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14057x2_3 : Sum (page 14057) 64 32 (-67436) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14057x1_3 : Sum (page 14057) 32 64 (-120179) := join (a:=32) (n:=32) (m:=32) (z:=(-52743)) (w:=(-67436)) p14057x1_2 p14057x2_3
private theorem p14057x0_3 : Sum (page 14057) 0 96 (-54676) := join (a:=0) (n:=32) (m:=64) (z:=65503) (w:=(-120179)) p14057x0_1 p14057x1_3
private theorem p14057x3_4 : Sum (page 14057) 96 32 47840 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14057x4_5 : Sum (page 14057) 128 32 7136 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14057x3_5 : Sum (page 14057) 96 64 54976 := join (a:=96) (n:=32) (m:=32) (z:=47840) (w:=7136) p14057x3_4 p14057x4_5
private theorem p14057x5_6 : Sum (page 14057) 160 32 2342 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14057x6_7 : Sum (page 14057) 192 6 4560 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14057x5_7 : Sum (page 14057) 160 38 6902 := join (a:=160) (n:=32) (m:=6) (z:=2342) (w:=4560) p14057x5_6 p14057x6_7
private theorem p14057x3_7 : Sum (page 14057) 96 102 61878 := join (a:=96) (n:=64) (m:=38) (z:=54976) (w:=6902) p14057x3_5 p14057x5_7
private theorem p14057x0_7 : Sum (page 14057) 0 198 7202 := join (a:=0) (n:=96) (m:=102) (z:=(-54676)) (w:=61878) p14057x0_3 p14057x3_7
private theorem r14057 : Mixed 14057 14058 := rect_one (certify (K:=350) (blocks:=198) (s:=(-2301)) (t:=7202) (by decide +kernel) s14057x0_2 p14057x0_7 (by decide +kernel))
private theorem g14057 : Mixed 14058 14071 := from_sparse (skip_interval (n:=13) (w:=0x2058103602028405202018102202) (by decide +kernel))
private theorem s14071x0_1 : Sum (candidate 14071) 1 192 1226 := checked (by decide +kernel)
private theorem s14071x1_2 : Sum (candidate 14071) 193 158 (-3379) := checked (by decide +kernel)
private theorem s14071x0_2 : Sum (candidate 14071) 1 350 (-2153) := join (a:=1) (n:=192) (m:=158) (z:=1226) (w:=(-3379)) s14071x0_1 s14071x1_2
private theorem p14071x0_1 : Sum (page 14071) 0 32 65432 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14071x1_2 : Sum (page 14071) 32 32 (-52706) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14071x2_3 : Sum (page 14071) 64 32 (-67309) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14071x1_3 : Sum (page 14071) 32 64 (-120015) := join (a:=32) (n:=32) (m:=32) (z:=(-52706)) (w:=(-67309)) p14071x1_2 p14071x2_3
private theorem p14071x0_3 : Sum (page 14071) 0 96 (-54583) := join (a:=0) (n:=32) (m:=64) (z:=65432) (w:=(-120015)) p14071x0_1 p14071x1_3
private theorem p14071x3_4 : Sum (page 14071) 96 32 47807 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14071x4_5 : Sum (page 14071) 128 32 7042 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14071x3_5 : Sum (page 14071) 96 64 54849 := join (a:=96) (n:=32) (m:=32) (z:=47807) (w:=7042) p14071x3_4 p14071x4_5
private theorem p14071x5_6 : Sum (page 14071) 160 32 2259 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14071x6_7 : Sum (page 14071) 192 6 4529 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14071x5_7 : Sum (page 14071) 160 38 6788 := join (a:=160) (n:=32) (m:=6) (z:=2259) (w:=4529) p14071x5_6 p14071x6_7
private theorem p14071x3_7 : Sum (page 14071) 96 102 61637 := join (a:=96) (n:=64) (m:=38) (z:=54849) (w:=6788) p14071x3_5 p14071x5_7
private theorem p14071x0_7 : Sum (page 14071) 0 198 7054 := join (a:=0) (n:=96) (m:=102) (z:=(-54583)) (w:=61637) p14071x0_3 p14071x3_7
private theorem r14071 : Mixed 14071 14072 := rect_one (certify (K:=350) (blocks:=198) (s:=(-2153)) (t:=7054) (by decide +kernel) s14071x0_2 p14071x0_7 (by decide +kernel))
private theorem g14071 : Mixed 14072 14081 := from_sparse (skip_interval (n:=9) (w:=0x37018080e040c8080608) (by decide +kernel))
private theorem s14081x0_1 : Sum (candidate 14081) 1 192 1037 := checked (by decide +kernel)
private theorem s14081x1_2 : Sum (candidate 14081) 193 158 (-3154) := checked (by decide +kernel)
private theorem s14081x0_2 : Sum (candidate 14081) 1 350 (-2117) := join (a:=1) (n:=192) (m:=158) (z:=1037) (w:=(-3154)) s14081x0_1 s14081x1_2
private theorem p14081x0_1 : Sum (page 14081) 0 32 65426 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14081x1_2 : Sum (page 14081) 32 32 (-52730) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14081x2_3 : Sum (page 14081) 64 32 (-67290) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14081x1_3 : Sum (page 14081) 32 64 (-120020) := join (a:=32) (n:=32) (m:=32) (z:=(-52730)) (w:=(-67290)) p14081x1_2 p14081x2_3
private theorem p14081x0_3 : Sum (page 14081) 0 96 (-54594) := join (a:=0) (n:=32) (m:=64) (z:=65426) (w:=(-120020)) p14081x0_1 p14081x1_3
private theorem p14081x3_4 : Sum (page 14081) 96 32 47750 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14081x4_5 : Sum (page 14081) 128 32 7107 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14081x3_5 : Sum (page 14081) 96 64 54857 := join (a:=96) (n:=32) (m:=32) (z:=47750) (w:=7107) p14081x3_4 p14081x4_5
private theorem p14081x5_6 : Sum (page 14081) 160 32 2232 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14081x6_7 : Sum (page 14081) 192 6 4523 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14081x5_7 : Sum (page 14081) 160 38 6755 := join (a:=160) (n:=32) (m:=6) (z:=2232) (w:=4523) p14081x5_6 p14081x6_7
private theorem p14081x3_7 : Sum (page 14081) 96 102 61612 := join (a:=96) (n:=64) (m:=38) (z:=54857) (w:=6755) p14081x3_5 p14081x5_7
private theorem p14081x0_7 : Sum (page 14081) 0 198 7018 := join (a:=0) (n:=96) (m:=102) (z:=(-54594)) (w:=61612) p14081x0_3 p14081x3_7
private theorem r14081 : Mixed 14081 14082 := rect_one (certify (K:=350) (blocks:=198) (s:=(-2117)) (t:=7018) (by decide +kernel) s14081x0_2 p14081x0_7 (by decide +kernel))
private theorem g14081 : Mixed 14082 14083 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s14083x0_1 : Sum (candidate 14083) 1 192 1051 := checked (by decide +kernel)
private theorem s14083x1_2 : Sum (candidate 14083) 193 158 (-3101) := checked (by decide +kernel)
private theorem s14083x0_2 : Sum (candidate 14083) 1 350 (-2050) := join (a:=1) (n:=192) (m:=158) (z:=1051) (w:=(-3101)) s14083x0_1 s14083x1_2
private theorem p14083x0_1 : Sum (page 14083) 0 32 65348 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14083x1_2 : Sum (page 14083) 32 32 (-52716) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14083x2_3 : Sum (page 14083) 64 32 (-67300) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14083x1_3 : Sum (page 14083) 32 64 (-120016) := join (a:=32) (n:=32) (m:=32) (z:=(-52716)) (w:=(-67300)) p14083x1_2 p14083x2_3
private theorem p14083x0_3 : Sum (page 14083) 0 96 (-54668) := join (a:=0) (n:=32) (m:=64) (z:=65348) (w:=(-120016)) p14083x0_1 p14083x1_3
private theorem p14083x3_4 : Sum (page 14083) 96 32 47734 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14083x4_5 : Sum (page 14083) 128 32 7072 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14083x3_5 : Sum (page 14083) 96 64 54806 := join (a:=96) (n:=32) (m:=32) (z:=47734) (w:=7072) p14083x3_4 p14083x4_5
private theorem p14083x5_6 : Sum (page 14083) 160 32 2276 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14083x6_7 : Sum (page 14083) 192 6 4537 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14083x5_7 : Sum (page 14083) 160 38 6813 := join (a:=160) (n:=32) (m:=6) (z:=2276) (w:=4537) p14083x5_6 p14083x6_7
private theorem p14083x3_7 : Sum (page 14083) 96 102 61619 := join (a:=96) (n:=64) (m:=38) (z:=54806) (w:=6813) p14083x3_5 p14083x5_7
private theorem p14083x0_7 : Sum (page 14083) 0 198 6951 := join (a:=0) (n:=96) (m:=102) (z:=(-54668)) (w:=61619) p14083x0_3 p14083x3_7
private theorem r14083 : Mixed 14083 14084 := rect_one (certify (K:=350) (blocks:=198) (s:=(-2050)) (t:=6951) (by decide +kernel) s14083x0_2 p14083x0_7 (by decide +kernel))
private theorem g14083 : Mixed 14084 14087 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s14087x0_1 : Sum (candidate 14087) 1 192 1035 := checked (by decide +kernel)
private theorem s14087x1_2 : Sum (candidate 14087) 193 158 (-3213) := checked (by decide +kernel)
private theorem s14087x0_2 : Sum (candidate 14087) 1 350 (-2178) := join (a:=1) (n:=192) (m:=158) (z:=1035) (w:=(-3213)) s14087x0_1 s14087x1_2
private theorem p14087x0_1 : Sum (page 14087) 0 32 65374 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14087x1_2 : Sum (page 14087) 32 32 (-52658) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14087x2_3 : Sum (page 14087) 64 32 (-67293) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14087x1_3 : Sum (page 14087) 32 64 (-119951) := join (a:=32) (n:=32) (m:=32) (z:=(-52658)) (w:=(-67293)) p14087x1_2 p14087x2_3
private theorem p14087x0_3 : Sum (page 14087) 0 96 (-54577) := join (a:=0) (n:=32) (m:=64) (z:=65374) (w:=(-119951)) p14087x0_1 p14087x1_3
private theorem p14087x3_4 : Sum (page 14087) 96 32 47732 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14087x4_5 : Sum (page 14087) 128 32 7116 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14087x3_5 : Sum (page 14087) 96 64 54848 := join (a:=96) (n:=32) (m:=32) (z:=47732) (w:=7116) p14087x3_4 p14087x4_5
private theorem p14087x5_6 : Sum (page 14087) 160 32 2286 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14087x6_7 : Sum (page 14087) 192 6 4522 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14087x5_7 : Sum (page 14087) 160 38 6808 := join (a:=160) (n:=32) (m:=6) (z:=2286) (w:=4522) p14087x5_6 p14087x6_7
private theorem p14087x3_7 : Sum (page 14087) 96 102 61656 := join (a:=96) (n:=64) (m:=38) (z:=54848) (w:=6808) p14087x3_5 p14087x5_7
private theorem p14087x0_7 : Sum (page 14087) 0 198 7079 := join (a:=0) (n:=96) (m:=102) (z:=(-54577)) (w:=61656) p14087x0_3 p14087x3_7
private theorem r14087 : Mixed 14087 14088 := rect_one (certify (K:=350) (blocks:=198) (s:=(-2178)) (t:=7079) (by decide +kernel) s14087x0_2 p14087x0_7 (by decide +kernel))
private theorem g14087 : Mixed 14088 14107 := from_sparse (skip_interval (n:=19) (w:=0x80a080480876040b8080610028082204018089208) (by decide +kernel))
private theorem s14107x0_1 : Sum (candidate 14107) 1 192 1069 := checked (by decide +kernel)
private theorem s14107x1_2 : Sum (candidate 14107) 193 157 (-3182) := checked (by decide +kernel)
private theorem s14107x0_2 : Sum (candidate 14107) 1 349 (-2113) := join (a:=1) (n:=192) (m:=157) (z:=1069) (w:=(-3182)) s14107x0_1 s14107x1_2
private theorem p14107x0_1 : Sum (page 14107) 0 32 65262 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14107x1_2 : Sum (page 14107) 32 32 (-52631) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14107x2_3 : Sum (page 14107) 64 32 (-67175) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14107x1_3 : Sum (page 14107) 32 64 (-119806) := join (a:=32) (n:=32) (m:=32) (z:=(-52631)) (w:=(-67175)) p14107x1_2 p14107x2_3
private theorem p14107x0_3 : Sum (page 14107) 0 96 (-54544) := join (a:=0) (n:=32) (m:=64) (z:=65262) (w:=(-119806)) p14107x0_1 p14107x1_3
private theorem p14107x3_4 : Sum (page 14107) 96 32 47649 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14107x4_5 : Sum (page 14107) 128 32 7141 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14107x3_5 : Sum (page 14107) 96 64 54790 := join (a:=96) (n:=32) (m:=32) (z:=47649) (w:=7141) p14107x3_4 p14107x4_5
private theorem p14107x5_6 : Sum (page 14107) 160 32 2233 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14107x6_7 : Sum (page 14107) 192 6 4521 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14107x5_7 : Sum (page 14107) 160 38 6754 := join (a:=160) (n:=32) (m:=6) (z:=2233) (w:=4521) p14107x5_6 p14107x6_7
private theorem p14107x3_7 : Sum (page 14107) 96 102 61544 := join (a:=96) (n:=64) (m:=38) (z:=54790) (w:=6754) p14107x3_5 p14107x5_7
private theorem p14107x0_7 : Sum (page 14107) 0 198 7000 := join (a:=0) (n:=96) (m:=102) (z:=(-54544)) (w:=61544) p14107x0_3 p14107x3_7
private theorem r14107 : Mixed 14107 14108 := rect_one (certify (K:=349) (blocks:=198) (s:=(-2113)) (t:=7000) (by decide +kernel) s14107x0_2 p14107x0_7 (by decide +kernel))
private theorem g14107 : Mixed 14108 14143 := from_sparse (skip_interval (n:=35) (w:=0x89e04048088608028080604068088e1001808e2040e8083608038082604018081620338080604) (by decide +kernel))
private theorem s14143x0_1 : Sum (candidate 14143) 1 192 1083 := checked (by decide +kernel)
private theorem s14143x1_2 : Sum (candidate 14143) 193 156 (-3052) := checked (by decide +kernel)
private theorem s14143x0_2 : Sum (candidate 14143) 1 348 (-1969) := join (a:=1) (n:=192) (m:=156) (z:=1083) (w:=(-3052)) s14143x0_1 s14143x1_2
private theorem p14143x0_1 : Sum (page 14143) 0 32 65106 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14143x1_2 : Sum (page 14143) 32 32 (-52505) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14143x2_3 : Sum (page 14143) 64 32 (-67051) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14143x1_3 : Sum (page 14143) 32 64 (-119556) := join (a:=32) (n:=32) (m:=32) (z:=(-52505)) (w:=(-67051)) p14143x1_2 p14143x2_3
private theorem p14143x0_3 : Sum (page 14143) 0 96 (-54450) := join (a:=0) (n:=32) (m:=64) (z:=65106) (w:=(-119556)) p14143x0_1 p14143x1_3
private theorem p14143x3_4 : Sum (page 14143) 96 32 47495 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14143x4_5 : Sum (page 14143) 128 32 7040 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14143x3_5 : Sum (page 14143) 96 64 54535 := join (a:=96) (n:=32) (m:=32) (z:=47495) (w:=7040) p14143x3_4 p14143x4_5
private theorem p14143x5_6 : Sum (page 14143) 160 32 2223 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14143x6_7 : Sum (page 14143) 192 6 4534 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14143x5_7 : Sum (page 14143) 160 38 6757 := join (a:=160) (n:=32) (m:=6) (z:=2223) (w:=4534) p14143x5_6 p14143x6_7
private theorem p14143x3_7 : Sum (page 14143) 96 102 61292 := join (a:=96) (n:=64) (m:=38) (z:=54535) (w:=6757) p14143x3_5 p14143x5_7
private theorem p14143x0_7 : Sum (page 14143) 0 198 6842 := join (a:=0) (n:=96) (m:=102) (z:=(-54450)) (w:=61292) p14143x0_3 p14143x3_7
private theorem r14143 : Mixed 14143 14144 := rect_one (certify (K:=348) (blocks:=198) (s:=(-1969)) (t:=6842) (by decide +kernel) s14143x0_2 p14143x0_7 (by decide +kernel))
private theorem g14143 : Mixed 14144 14149 := from_sparse (skip_interval (n:=5) (w:=0x4038080640) (by decide +kernel))
private theorem s14149x0_1 : Sum (candidate 14149) 1 192 1042 := checked (by decide +kernel)
private theorem s14149x1_2 : Sum (candidate 14149) 193 156 (-3190) := checked (by decide +kernel)
private theorem s14149x0_2 : Sum (candidate 14149) 1 348 (-2148) := join (a:=1) (n:=192) (m:=156) (z:=1042) (w:=(-3190)) s14149x0_1 s14149x1_2
private theorem p14149x0_1 : Sum (page 14149) 0 32 65122 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14149x1_2 : Sum (page 14149) 32 32 (-52445) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14149x2_3 : Sum (page 14149) 64 32 (-66994) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14149x1_3 : Sum (page 14149) 32 64 (-119439) := join (a:=32) (n:=32) (m:=32) (z:=(-52445)) (w:=(-66994)) p14149x1_2 p14149x2_3
private theorem p14149x0_3 : Sum (page 14149) 0 96 (-54317) := join (a:=0) (n:=32) (m:=64) (z:=65122) (w:=(-119439)) p14149x0_1 p14149x1_3
private theorem p14149x3_4 : Sum (page 14149) 96 32 47547 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14149x4_5 : Sum (page 14149) 128 32 7064 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14149x3_5 : Sum (page 14149) 96 64 54611 := join (a:=96) (n:=32) (m:=32) (z:=47547) (w:=7064) p14149x3_4 p14149x4_5
private theorem p14149x5_6 : Sum (page 14149) 160 32 2223 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14149x6_7 : Sum (page 14149) 192 6 4504 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14149x5_7 : Sum (page 14149) 160 38 6727 := join (a:=160) (n:=32) (m:=6) (z:=2223) (w:=4504) p14149x5_6 p14149x6_7
private theorem p14149x3_7 : Sum (page 14149) 96 102 61338 := join (a:=96) (n:=64) (m:=38) (z:=54611) (w:=6727) p14149x3_5 p14149x5_7
private theorem p14149x0_7 : Sum (page 14149) 0 198 7021 := join (a:=0) (n:=96) (m:=102) (z:=(-54317)) (w:=61338) p14149x0_3 p14149x3_7
private theorem r14149 : Mixed 14149 14150 := rect_one (certify (K:=348) (blocks:=198) (s:=(-2148)) (t:=7021) (by decide +kernel) s14149x0_2 p14149x0_7 (by decide +kernel))
private theorem g14149 : Mixed 14150 14153 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s14153x0_1 : Sum (candidate 14153) 1 192 1146 := checked (by decide +kernel)
private theorem s14153x1_2 : Sum (candidate 14153) 193 158 (-3137) := checked (by decide +kernel)
private theorem s14153x0_2 : Sum (candidate 14153) 1 350 (-1991) := join (a:=1) (n:=192) (m:=158) (z:=1146) (w:=(-3137)) s14153x0_1 s14153x1_2
private theorem p14153x0_1 : Sum (page 14153) 0 32 65091 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14153x1_2 : Sum (page 14153) 32 32 (-52477) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14153x2_3 : Sum (page 14153) 64 32 (-67056) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14153x1_3 : Sum (page 14153) 32 64 (-119533) := join (a:=32) (n:=32) (m:=32) (z:=(-52477)) (w:=(-67056)) p14153x1_2 p14153x2_3
private theorem p14153x0_3 : Sum (page 14153) 0 96 (-54442) := join (a:=0) (n:=32) (m:=64) (z:=65091) (w:=(-119533)) p14153x0_1 p14153x1_3
private theorem p14153x3_4 : Sum (page 14153) 96 32 47494 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14153x4_5 : Sum (page 14153) 128 32 7058 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14153x3_5 : Sum (page 14153) 96 64 54552 := join (a:=96) (n:=32) (m:=32) (z:=47494) (w:=7058) p14153x3_4 p14153x4_5
private theorem p14153x5_6 : Sum (page 14153) 160 32 2280 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14153x6_7 : Sum (page 14153) 192 5 3802 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14153x5_7 : Sum (page 14153) 160 37 6082 := join (a:=160) (n:=32) (m:=5) (z:=2280) (w:=3802) p14153x5_6 p14153x6_7
private theorem p14153x3_7 : Sum (page 14153) 96 101 60634 := join (a:=96) (n:=64) (m:=37) (z:=54552) (w:=6082) p14153x3_5 p14153x5_7
private theorem p14153x0_7 : Sum (page 14153) 0 197 6192 := join (a:=0) (n:=96) (m:=101) (z:=(-54442)) (w:=60634) p14153x0_3 p14153x3_7
private theorem r14153 : Mixed 14153 14154 := rect_one (certify (K:=350) (blocks:=197) (s:=(-1991)) (t:=6192) (by decide +kernel) s14153x0_2 p14153x0_7 (by decide +kernel))
private theorem g14153 : Mixed 14154 14159 := from_sparse (skip_interval (n:=5) (w:=0x2048100a02) (by decide +kernel))
private theorem s14159x0_1 : Sum (candidate 14159) 1 192 856 := checked (by decide +kernel)
private theorem s14159x1_2 : Sum (candidate 14159) 193 158 (-3002) := checked (by decide +kernel)
private theorem s14159x0_2 : Sum (candidate 14159) 1 350 (-2146) := join (a:=1) (n:=192) (m:=158) (z:=856) (w:=(-3002)) s14159x0_1 s14159x1_2
private theorem p14159x0_1 : Sum (page 14159) 0 32 65052 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14159x1_2 : Sum (page 14159) 32 32 (-52476) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14159x2_3 : Sum (page 14159) 64 32 (-66897) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14159x1_3 : Sum (page 14159) 32 64 (-119373) := join (a:=32) (n:=32) (m:=32) (z:=(-52476)) (w:=(-66897)) p14159x1_2 p14159x2_3
private theorem p14159x0_3 : Sum (page 14159) 0 96 (-54321) := join (a:=0) (n:=32) (m:=64) (z:=65052) (w:=(-119373)) p14159x0_1 p14159x1_3
private theorem p14159x3_4 : Sum (page 14159) 96 32 47521 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14159x4_5 : Sum (page 14159) 128 32 7031 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14159x3_5 : Sum (page 14159) 96 64 54552 := join (a:=96) (n:=32) (m:=32) (z:=47521) (w:=7031) p14159x3_4 p14159x4_5
private theorem p14159x5_6 : Sum (page 14159) 160 32 2317 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14159x6_7 : Sum (page 14159) 192 5 3799 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14159x5_7 : Sum (page 14159) 160 37 6116 := join (a:=160) (n:=32) (m:=5) (z:=2317) (w:=3799) p14159x5_6 p14159x6_7
private theorem p14159x3_7 : Sum (page 14159) 96 101 60668 := join (a:=96) (n:=64) (m:=37) (z:=54552) (w:=6116) p14159x3_5 p14159x5_7
private theorem p14159x0_7 : Sum (page 14159) 0 197 6347 := join (a:=0) (n:=96) (m:=101) (z:=(-54321)) (w:=60668) p14159x0_3 p14159x3_7
private theorem r14159 : Mixed 14159 14160 := rect_one (certify (K:=350) (blocks:=197) (s:=(-2146)) (t:=6347) (by decide +kernel) s14159x0_2 p14159x0_7 (by decide +kernel))
private theorem g14159 : Mixed 14160 14173 := from_sparse (skip_interval (n:=13) (w:=0x41280806080f8080a04018086210) (by decide +kernel))
private theorem s14173x0_1 : Sum (candidate 14173) 1 192 861 := checked (by decide +kernel)
private theorem s14173x1_2 : Sum (candidate 14173) 193 157 (-3099) := checked (by decide +kernel)
private theorem s14173x0_2 : Sum (candidate 14173) 1 349 (-2238) := join (a:=1) (n:=192) (m:=157) (z:=861) (w:=(-3099)) s14173x0_1 s14173x1_2
private theorem p14173x0_1 : Sum (page 14173) 0 32 65002 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14173x1_2 : Sum (page 14173) 32 32 (-52359) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14173x2_3 : Sum (page 14173) 64 32 (-66900) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14173x1_3 : Sum (page 14173) 32 64 (-119259) := join (a:=32) (n:=32) (m:=32) (z:=(-52359)) (w:=(-66900)) p14173x1_2 p14173x2_3
private theorem p14173x0_3 : Sum (page 14173) 0 96 (-54257) := join (a:=0) (n:=32) (m:=64) (z:=65002) (w:=(-119259)) p14173x0_1 p14173x1_3
private theorem p14173x3_4 : Sum (page 14173) 96 32 47495 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14173x4_5 : Sum (page 14173) 128 32 7020 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14173x3_5 : Sum (page 14173) 96 64 54515 := join (a:=96) (n:=32) (m:=32) (z:=47495) (w:=7020) p14173x3_4 p14173x4_5
private theorem p14173x5_6 : Sum (page 14173) 160 32 2340 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14173x6_7 : Sum (page 14173) 192 5 3829 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14173x5_7 : Sum (page 14173) 160 37 6169 := join (a:=160) (n:=32) (m:=5) (z:=2340) (w:=3829) p14173x5_6 p14173x6_7
private theorem p14173x3_7 : Sum (page 14173) 96 101 60684 := join (a:=96) (n:=64) (m:=37) (z:=54515) (w:=6169) p14173x3_5 p14173x5_7
private theorem p14173x0_7 : Sum (page 14173) 0 197 6427 := join (a:=0) (n:=96) (m:=101) (z:=(-54257)) (w:=60684) p14173x0_3 p14173x3_7
private theorem r14173 : Mixed 14173 14174 := rect_one (certify (K:=349) (blocks:=197) (s:=(-2238)) (t:=6427) (by decide +kernel) s14173x0_2 p14173x0_7 (by decide +kernel))
private theorem g14173 : Mixed 14174 14177 := from_sparse (skip_interval (n:=3) (w:=0x80a202) (by decide +kernel))
private theorem s14177x0_1 : Sum (candidate 14177) 1 192 924 := checked (by decide +kernel)
private theorem s14177x1_2 : Sum (candidate 14177) 193 157 (-3049) := checked (by decide +kernel)
private theorem s14177x0_2 : Sum (candidate 14177) 1 349 (-2125) := join (a:=1) (n:=192) (m:=157) (z:=924) (w:=(-3049)) s14177x0_1 s14177x1_2
private theorem p14177x0_1 : Sum (page 14177) 0 32 64927 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14177x1_2 : Sum (page 14177) 32 32 (-52343) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14177x2_3 : Sum (page 14177) 64 32 (-66792) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14177x1_3 : Sum (page 14177) 32 64 (-119135) := join (a:=32) (n:=32) (m:=32) (z:=(-52343)) (w:=(-66792)) p14177x1_2 p14177x2_3
private theorem p14177x0_3 : Sum (page 14177) 0 96 (-54208) := join (a:=0) (n:=32) (m:=64) (z:=64927) (w:=(-119135)) p14177x0_1 p14177x1_3
private theorem p14177x3_4 : Sum (page 14177) 96 32 47400 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14177x4_5 : Sum (page 14177) 128 32 7020 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14177x3_5 : Sum (page 14177) 96 64 54420 := join (a:=96) (n:=32) (m:=32) (z:=47400) (w:=7020) p14177x3_4 p14177x4_5
private theorem p14177x5_6 : Sum (page 14177) 160 32 2258 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14177x6_7 : Sum (page 14177) 192 5 3844 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14177x5_7 : Sum (page 14177) 160 37 6102 := join (a:=160) (n:=32) (m:=5) (z:=2258) (w:=3844) p14177x5_6 p14177x6_7
private theorem p14177x3_7 : Sum (page 14177) 96 101 60522 := join (a:=96) (n:=64) (m:=37) (z:=54420) (w:=6102) p14177x3_5 p14177x5_7
private theorem p14177x0_7 : Sum (page 14177) 0 197 6314 := join (a:=0) (n:=96) (m:=101) (z:=(-54208)) (w:=60522) p14177x0_3 p14177x3_7
private theorem r14177 : Mixed 14177 14178 := rect_one (certify (K:=349) (blocks:=197) (s:=(-2125)) (t:=6314) (by decide +kernel) s14177x0_2 p14177x0_7 (by decide +kernel))
private theorem g14177 : Mixed 14178 14197 := from_sparse (skip_interval (n:=19) (w:=0x100a02048402e02038100602028201a02018101602) (by decide +kernel))
private theorem s14197x0_1 : Sum (candidate 14197) 1 192 971 := checked (by decide +kernel)
private theorem s14197x1_2 : Sum (candidate 14197) 193 157 (-3183) := checked (by decide +kernel)
private theorem s14197x0_2 : Sum (candidate 14197) 1 349 (-2212) := join (a:=1) (n:=192) (m:=157) (z:=971) (w:=(-3183)) s14197x0_1 s14197x1_2
private theorem p14197x0_1 : Sum (page 14197) 0 32 64857 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14197x1_2 : Sum (page 14197) 32 32 (-52256) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14197x2_3 : Sum (page 14197) 64 32 (-66741) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14197x1_3 : Sum (page 14197) 32 64 (-118997) := join (a:=32) (n:=32) (m:=32) (z:=(-52256)) (w:=(-66741)) p14197x1_2 p14197x2_3
private theorem p14197x0_3 : Sum (page 14197) 0 96 (-54140) := join (a:=0) (n:=32) (m:=64) (z:=64857) (w:=(-118997)) p14197x0_1 p14197x1_3
private theorem p14197x3_4 : Sum (page 14197) 96 32 47353 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14197x4_5 : Sum (page 14197) 128 32 7058 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14197x3_5 : Sum (page 14197) 96 64 54411 := join (a:=96) (n:=32) (m:=32) (z:=47353) (w:=7058) p14197x3_4 p14197x4_5
private theorem p14197x5_6 : Sum (page 14197) 160 32 2331 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14197x6_7 : Sum (page 14197) 192 5 3799 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14197x5_7 : Sum (page 14197) 160 37 6130 := join (a:=160) (n:=32) (m:=5) (z:=2331) (w:=3799) p14197x5_6 p14197x6_7
private theorem p14197x3_7 : Sum (page 14197) 96 101 60541 := join (a:=96) (n:=64) (m:=37) (z:=54411) (w:=6130) p14197x3_5 p14197x5_7
private theorem p14197x0_7 : Sum (page 14197) 0 197 6401 := join (a:=0) (n:=96) (m:=101) (z:=(-54140)) (w:=60541) p14197x0_3 p14197x3_7
private theorem r14197 : Mixed 14197 14198 := rect_one (certify (K:=349) (blocks:=197) (s:=(-2212)) (t:=6401) (by decide +kernel) s14197x0_2 p14197x0_7 (by decide +kernel))
private theorem g14197 : Mixed 14198 14207 := from_sparse (skip_interval (n:=9) (w:=0x2018100e02058200602) (by decide +kernel))
private theorem s14207x0_1 : Sum (candidate 14207) 1 192 932 := checked (by decide +kernel)
private theorem s14207x1_2 : Sum (candidate 14207) 193 156 (-2997) := checked (by decide +kernel)
private theorem s14207x0_2 : Sum (candidate 14207) 1 348 (-2065) := join (a:=1) (n:=192) (m:=156) (z:=932) (w:=(-2997)) s14207x0_1 s14207x1_2
private theorem p14207x0_1 : Sum (page 14207) 0 32 64878 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14207x1_2 : Sum (page 14207) 32 32 (-52320) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14207x2_3 : Sum (page 14207) 64 32 (-66741) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14207x1_3 : Sum (page 14207) 32 64 (-119061) := join (a:=32) (n:=32) (m:=32) (z:=(-52320)) (w:=(-66741)) p14207x1_2 p14207x2_3
private theorem p14207x0_3 : Sum (page 14207) 0 96 (-54183) := join (a:=0) (n:=32) (m:=64) (z:=64878) (w:=(-119061)) p14207x0_1 p14207x1_3
private theorem p14207x3_4 : Sum (page 14207) 96 32 47308 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14207x4_5 : Sum (page 14207) 128 32 7038 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14207x3_5 : Sum (page 14207) 96 64 54346 := join (a:=96) (n:=32) (m:=32) (z:=47308) (w:=7038) p14207x3_4 p14207x4_5
private theorem p14207x5_6 : Sum (page 14207) 160 32 2272 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14207x6_7 : Sum (page 14207) 192 5 3807 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14207x5_7 : Sum (page 14207) 160 37 6079 := join (a:=160) (n:=32) (m:=5) (z:=2272) (w:=3807) p14207x5_6 p14207x6_7
private theorem p14207x3_7 : Sum (page 14207) 96 101 60425 := join (a:=96) (n:=64) (m:=37) (z:=54346) (w:=6079) p14207x3_5 p14207x5_7
private theorem p14207x0_7 : Sum (page 14207) 0 197 6242 := join (a:=0) (n:=96) (m:=101) (z:=(-54183)) (w:=60425) p14207x0_3 p14207x3_7
private theorem r14207 : Mixed 14207 14208 := rect_one (certify (K:=348) (blocks:=197) (s:=(-2065)) (t:=6242) (by decide +kernel) s14207x0_2 p14207x0_7 (by decide +kernel))
private theorem g14207 : Mixed 14208 14221 := from_sparse (skip_interval (n:=13) (w:=0x41d8080608028087a04048081a6f) (by decide +kernel))
private theorem h0_1 : Mixed 13723 13724 := r13723
private theorem h1_2 : Mixed 13724 13729 := g13723
private theorem h2_3 : Mixed 13729 13730 := r13729
private theorem h1_3 : Mixed 13724 13730 := mixed_join (b:=13729) h1_2 h2_3
private theorem h0_3 : Mixed 13723 13730 := mixed_join (b:=13724) h0_1 h1_3
private theorem h3_4 : Mixed 13730 13751 := g13729
private theorem h4_5 : Mixed 13751 13752 := r13751
private theorem h5_6 : Mixed 13752 13757 := g13751
private theorem h4_6 : Mixed 13751 13757 := mixed_join (b:=13752) h4_5 h5_6
private theorem h3_6 : Mixed 13730 13757 := mixed_join (b:=13751) h3_4 h4_6
private theorem h0_6 : Mixed 13723 13757 := mixed_join (b:=13730) h0_3 h3_6
private theorem h6_7 : Mixed 13757 13758 := r13757
private theorem h7_8 : Mixed 13758 13759 := g13757
private theorem h8_9 : Mixed 13759 13760 := r13759
private theorem h7_9 : Mixed 13758 13760 := mixed_join (b:=13759) h7_8 h8_9
private theorem h6_9 : Mixed 13757 13760 := mixed_join (b:=13758) h6_7 h7_9
private theorem h9_10 : Mixed 13760 13763 := g13759
private theorem h10_11 : Mixed 13763 13764 := r13763
private theorem h11_12 : Mixed 13764 13781 := g13763
private theorem h10_12 : Mixed 13763 13781 := mixed_join (b:=13764) h10_11 h11_12
private theorem h9_12 : Mixed 13760 13781 := mixed_join (b:=13763) h9_10 h10_12
private theorem h6_12 : Mixed 13757 13781 := mixed_join (b:=13760) h6_9 h9_12
private theorem h0_12 : Mixed 13723 13781 := mixed_join (b:=13757) h0_6 h6_12
private theorem h12_13 : Mixed 13781 13782 := r13781
private theorem h13_14 : Mixed 13782 13789 := g13781
private theorem h14_15 : Mixed 13789 13790 := r13789
private theorem h13_15 : Mixed 13782 13790 := mixed_join (b:=13789) h13_14 h14_15
private theorem h12_15 : Mixed 13781 13790 := mixed_join (b:=13782) h12_13 h13_15
private theorem h15_16 : Mixed 13790 13799 := g13789
private theorem h16_17 : Mixed 13799 13800 := r13799
private theorem h17_18 : Mixed 13800 13807 := g13799
private theorem h16_18 : Mixed 13799 13807 := mixed_join (b:=13800) h16_17 h17_18
private theorem h15_18 : Mixed 13790 13807 := mixed_join (b:=13799) h15_16 h16_18
private theorem h12_18 : Mixed 13781 13807 := mixed_join (b:=13790) h12_15 h15_18
private theorem h18_19 : Mixed 13807 13808 := r13807
private theorem h19_20 : Mixed 13808 13829 := g13807
private theorem h20_21 : Mixed 13829 13830 := r13829
private theorem h19_21 : Mixed 13808 13830 := mixed_join (b:=13829) h19_20 h20_21
private theorem h18_21 : Mixed 13807 13830 := mixed_join (b:=13808) h18_19 h19_21
private theorem h21_22 : Mixed 13830 13831 := g13829
private theorem h22_23 : Mixed 13831 13832 := r13831
private theorem h23_24 : Mixed 13832 13841 := g13831
private theorem h22_24 : Mixed 13831 13841 := mixed_join (b:=13832) h22_23 h23_24
private theorem h21_24 : Mixed 13830 13841 := mixed_join (b:=13831) h21_22 h22_24
private theorem h18_24 : Mixed 13807 13841 := mixed_join (b:=13830) h18_21 h21_24
private theorem h12_24 : Mixed 13781 13841 := mixed_join (b:=13807) h12_18 h18_24
private theorem h0_24 : Mixed 13723 13841 := mixed_join (b:=13781) h0_12 h12_24
private theorem h24_25 : Mixed 13841 13842 := r13841
private theorem h25_26 : Mixed 13842 13859 := g13841
private theorem h26_27 : Mixed 13859 13860 := r13859
private theorem h25_27 : Mixed 13842 13860 := mixed_join (b:=13859) h25_26 h26_27
private theorem h24_27 : Mixed 13841 13860 := mixed_join (b:=13842) h24_25 h25_27
private theorem h27_28 : Mixed 13860 13873 := g13859
private theorem h28_29 : Mixed 13873 13874 := r13873
private theorem h29_30 : Mixed 13874 13877 := g13873
private theorem h28_30 : Mixed 13873 13877 := mixed_join (b:=13874) h28_29 h29_30
private theorem h27_30 : Mixed 13860 13877 := mixed_join (b:=13873) h27_28 h28_30
private theorem h24_30 : Mixed 13841 13877 := mixed_join (b:=13860) h24_27 h27_30
private theorem h30_31 : Mixed 13877 13878 := r13877
private theorem h31_32 : Mixed 13878 13879 := g13877
private theorem h32_33 : Mixed 13879 13880 := r13879
private theorem h31_33 : Mixed 13878 13880 := mixed_join (b:=13879) h31_32 h32_33
private theorem h30_33 : Mixed 13877 13880 := mixed_join (b:=13878) h30_31 h31_33
private theorem h33_34 : Mixed 13880 13883 := g13879
private theorem h34_35 : Mixed 13883 13884 := r13883
private theorem h35_36 : Mixed 13884 13901 := g13883
private theorem h34_36 : Mixed 13883 13901 := mixed_join (b:=13884) h34_35 h35_36
private theorem h33_36 : Mixed 13880 13901 := mixed_join (b:=13883) h33_34 h34_36
private theorem h30_36 : Mixed 13877 13901 := mixed_join (b:=13880) h30_33 h33_36
private theorem h24_36 : Mixed 13841 13901 := mixed_join (b:=13877) h24_30 h30_36
private theorem h36_37 : Mixed 13901 13902 := r13901
private theorem h37_38 : Mixed 13902 13903 := g13901
private theorem h38_39 : Mixed 13903 13904 := r13903
private theorem h37_39 : Mixed 13902 13904 := mixed_join (b:=13903) h37_38 h38_39
private theorem h36_39 : Mixed 13901 13904 := mixed_join (b:=13902) h36_37 h37_39
private theorem h39_40 : Mixed 13904 13907 := g13903
private theorem h40_41 : Mixed 13907 13908 := r13907
private theorem h41_42 : Mixed 13908 13913 := g13907
private theorem h40_42 : Mixed 13907 13913 := mixed_join (b:=13908) h40_41 h41_42
private theorem h39_42 : Mixed 13904 13913 := mixed_join (b:=13907) h39_40 h40_42
private theorem h36_42 : Mixed 13901 13913 := mixed_join (b:=13904) h36_39 h39_42
private theorem h42_43 : Mixed 13913 13914 := r13913
private theorem h43_44 : Mixed 13914 13921 := g13913
private theorem h44_45 : Mixed 13921 13922 := r13921
private theorem h43_45 : Mixed 13914 13922 := mixed_join (b:=13921) h43_44 h44_45
private theorem h42_45 : Mixed 13913 13922 := mixed_join (b:=13914) h42_43 h43_45
private theorem h45_46 : Mixed 13922 13931 := g13921
private theorem h46_47 : Mixed 13931 13932 := r13931
private theorem h47_48 : Mixed 13932 13933 := g13931
private theorem h46_48 : Mixed 13931 13933 := mixed_join (b:=13932) h46_47 h47_48
private theorem h45_48 : Mixed 13922 13933 := mixed_join (b:=13931) h45_46 h46_48
private theorem h42_48 : Mixed 13913 13933 := mixed_join (b:=13922) h42_45 h45_48
private theorem h36_48 : Mixed 13901 13933 := mixed_join (b:=13913) h36_42 h42_48
private theorem h24_48 : Mixed 13841 13933 := mixed_join (b:=13901) h24_36 h36_48
private theorem h0_48 : Mixed 13723 13933 := mixed_join (b:=13841) h0_24 h24_48
private theorem h48_49 : Mixed 13933 13934 := r13933
private theorem h49_50 : Mixed 13934 13963 := g13933
private theorem h50_51 : Mixed 13963 13964 := r13963
private theorem h49_51 : Mixed 13934 13964 := mixed_join (b:=13963) h49_50 h50_51
private theorem h48_51 : Mixed 13933 13964 := mixed_join (b:=13934) h48_49 h49_51
private theorem h51_52 : Mixed 13964 13967 := g13963
private theorem h52_53 : Mixed 13967 13968 := r13967
private theorem h53_54 : Mixed 13968 13997 := g13967
private theorem h52_54 : Mixed 13967 13997 := mixed_join (b:=13968) h52_53 h53_54
private theorem h51_54 : Mixed 13964 13997 := mixed_join (b:=13967) h51_52 h52_54
private theorem h48_54 : Mixed 13933 13997 := mixed_join (b:=13964) h48_51 h51_54
private theorem h54_55 : Mixed 13997 13998 := r13997
private theorem h55_56 : Mixed 13998 13999 := g13997
private theorem h56_57 : Mixed 13999 14000 := r13999
private theorem h55_57 : Mixed 13998 14000 := mixed_join (b:=13999) h55_56 h56_57
private theorem h54_57 : Mixed 13997 14000 := mixed_join (b:=13998) h54_55 h55_57
private theorem h57_58 : Mixed 14000 14009 := g13999
private theorem h58_59 : Mixed 14009 14010 := r14009
private theorem h59_60 : Mixed 14010 14011 := g14009
private theorem h58_60 : Mixed 14009 14011 := mixed_join (b:=14010) h58_59 h59_60
private theorem h57_60 : Mixed 14000 14011 := mixed_join (b:=14009) h57_58 h58_60
private theorem h54_60 : Mixed 13997 14011 := mixed_join (b:=14000) h54_57 h57_60
private theorem h48_60 : Mixed 13933 14011 := mixed_join (b:=13997) h48_54 h54_60
private theorem h60_61 : Mixed 14011 14012 := r14011
private theorem h61_62 : Mixed 14012 14029 := g14011
private theorem h62_63 : Mixed 14029 14030 := r14029
private theorem h61_63 : Mixed 14012 14030 := mixed_join (b:=14029) h61_62 h62_63
private theorem h60_63 : Mixed 14011 14030 := mixed_join (b:=14012) h60_61 h61_63
private theorem h63_64 : Mixed 14030 14033 := g14029
private theorem h64_65 : Mixed 14033 14034 := r14033
private theorem h65_66 : Mixed 14034 14051 := g14033
private theorem h64_66 : Mixed 14033 14051 := mixed_join (b:=14034) h64_65 h65_66
private theorem h63_66 : Mixed 14030 14051 := mixed_join (b:=14033) h63_64 h64_66
private theorem h60_66 : Mixed 14011 14051 := mixed_join (b:=14030) h60_63 h63_66
private theorem h66_67 : Mixed 14051 14052 := r14051
private theorem h67_68 : Mixed 14052 14057 := g14051
private theorem h68_69 : Mixed 14057 14058 := r14057
private theorem h67_69 : Mixed 14052 14058 := mixed_join (b:=14057) h67_68 h68_69
private theorem h66_69 : Mixed 14051 14058 := mixed_join (b:=14052) h66_67 h67_69
private theorem h69_70 : Mixed 14058 14071 := g14057
private theorem h70_71 : Mixed 14071 14072 := r14071
private theorem h71_72 : Mixed 14072 14081 := g14071
private theorem h70_72 : Mixed 14071 14081 := mixed_join (b:=14072) h70_71 h71_72
private theorem h69_72 : Mixed 14058 14081 := mixed_join (b:=14071) h69_70 h70_72
private theorem h66_72 : Mixed 14051 14081 := mixed_join (b:=14058) h66_69 h69_72
private theorem h60_72 : Mixed 14011 14081 := mixed_join (b:=14051) h60_66 h66_72
private theorem h48_72 : Mixed 13933 14081 := mixed_join (b:=14011) h48_60 h60_72
private theorem h72_73 : Mixed 14081 14082 := r14081
private theorem h73_74 : Mixed 14082 14083 := g14081
private theorem h74_75 : Mixed 14083 14084 := r14083
private theorem h73_75 : Mixed 14082 14084 := mixed_join (b:=14083) h73_74 h74_75
private theorem h72_75 : Mixed 14081 14084 := mixed_join (b:=14082) h72_73 h73_75
private theorem h75_76 : Mixed 14084 14087 := g14083
private theorem h76_77 : Mixed 14087 14088 := r14087
private theorem h77_78 : Mixed 14088 14107 := g14087
private theorem h76_78 : Mixed 14087 14107 := mixed_join (b:=14088) h76_77 h77_78
private theorem h75_78 : Mixed 14084 14107 := mixed_join (b:=14087) h75_76 h76_78
private theorem h72_78 : Mixed 14081 14107 := mixed_join (b:=14084) h72_75 h75_78
private theorem h78_79 : Mixed 14107 14108 := r14107
private theorem h79_80 : Mixed 14108 14143 := g14107
private theorem h80_81 : Mixed 14143 14144 := r14143
private theorem h79_81 : Mixed 14108 14144 := mixed_join (b:=14143) h79_80 h80_81
private theorem h78_81 : Mixed 14107 14144 := mixed_join (b:=14108) h78_79 h79_81
private theorem h81_82 : Mixed 14144 14149 := g14143
private theorem h82_83 : Mixed 14149 14150 := r14149
private theorem h83_84 : Mixed 14150 14153 := g14149
private theorem h82_84 : Mixed 14149 14153 := mixed_join (b:=14150) h82_83 h83_84
private theorem h81_84 : Mixed 14144 14153 := mixed_join (b:=14149) h81_82 h82_84
private theorem h78_84 : Mixed 14107 14153 := mixed_join (b:=14144) h78_81 h81_84
private theorem h72_84 : Mixed 14081 14153 := mixed_join (b:=14107) h72_78 h78_84
private theorem h84_85 : Mixed 14153 14154 := r14153
private theorem h85_86 : Mixed 14154 14159 := g14153
private theorem h86_87 : Mixed 14159 14160 := r14159
private theorem h85_87 : Mixed 14154 14160 := mixed_join (b:=14159) h85_86 h86_87
private theorem h84_87 : Mixed 14153 14160 := mixed_join (b:=14154) h84_85 h85_87
private theorem h87_88 : Mixed 14160 14173 := g14159
private theorem h88_89 : Mixed 14173 14174 := r14173
private theorem h89_90 : Mixed 14174 14177 := g14173
private theorem h88_90 : Mixed 14173 14177 := mixed_join (b:=14174) h88_89 h89_90
private theorem h87_90 : Mixed 14160 14177 := mixed_join (b:=14173) h87_88 h88_90
private theorem h84_90 : Mixed 14153 14177 := mixed_join (b:=14160) h84_87 h87_90
private theorem h90_91 : Mixed 14177 14178 := r14177
private theorem h91_92 : Mixed 14178 14197 := g14177
private theorem h92_93 : Mixed 14197 14198 := r14197
private theorem h91_93 : Mixed 14178 14198 := mixed_join (b:=14197) h91_92 h92_93
private theorem h90_93 : Mixed 14177 14198 := mixed_join (b:=14178) h90_91 h91_93
private theorem h93_94 : Mixed 14198 14207 := g14197
private theorem h94_95 : Mixed 14207 14208 := r14207
private theorem h95_96 : Mixed 14208 14221 := g14207
private theorem h94_96 : Mixed 14207 14221 := mixed_join (b:=14208) h94_95 h95_96
private theorem h93_96 : Mixed 14198 14221 := mixed_join (b:=14207) h93_94 h94_96
private theorem h90_96 : Mixed 14177 14221 := mixed_join (b:=14198) h90_93 h93_96
private theorem h84_96 : Mixed 14153 14221 := mixed_join (b:=14177) h84_90 h90_96
private theorem h72_96 : Mixed 14081 14221 := mixed_join (b:=14153) h72_84 h84_96
private theorem h48_96 : Mixed 13933 14221 := mixed_join (b:=14081) h48_72 h72_96
private theorem h0_96 : Mixed 13723 14221 := mixed_join (b:=13933) h0_48 h48_96
public theorem rows : Mixed 13723 14221 := h0_96
end ButheNumeric.Rect.RectGroup035
