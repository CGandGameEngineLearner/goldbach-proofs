module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup022
private theorem s8009x0_1 : Sum (candidate 8009) 1 192 2259 := checked (by decide +kernel)
private theorem s8009x1_2 : Sum (candidate 8009) 193 192 (-7674) := checked (by decide +kernel)
private theorem s8009x2_3 : Sum (candidate 8009) 385 81 6762 := checked (by decide +kernel)
private theorem s8009x1_3 : Sum (candidate 8009) 193 273 (-912) := join (a:=193) (n:=192) (m:=81) (z:=(-7674)) (w:=6762) s8009x1_2 s8009x2_3
private theorem s8009x0_3 : Sum (candidate 8009) 1 465 1347 := join (a:=1) (n:=192) (m:=273) (z:=2259) (w:=(-912)) s8009x0_1 s8009x1_3
private theorem p8009x0_1 : Sum (page 8009) 0 32 115049 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8009x1_2 : Sum (page 8009) 32 32 (-92696) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8009x0_2 : Sum (page 8009) 0 64 22353 := join (a:=0) (n:=32) (m:=32) (z:=115049) (w:=(-92696)) p8009x0_1 p8009x1_2
private theorem p8009x2_3 : Sum (page 8009) 64 32 (-118446) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8009x3_4 : Sum (page 8009) 96 32 83980 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8009x2_4 : Sum (page 8009) 64 64 (-34466) := join (a:=64) (n:=32) (m:=32) (z:=(-118446)) (w:=83980) p8009x2_3 p8009x3_4
private theorem p8009x0_4 : Sum (page 8009) 0 128 (-12113) := join (a:=0) (n:=64) (m:=64) (z:=22353) (w:=(-34466)) p8009x0_2 p8009x2_4
private theorem p8009x4_5 : Sum (page 8009) 128 32 12372 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8009x5_6 : Sum (page 8009) 160 32 4045 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8009x4_6 : Sum (page 8009) 128 64 16417 := join (a:=128) (n:=32) (m:=32) (z:=12372) (w:=4045) p8009x4_5 p8009x5_6
private theorem p8009x6_7 : Sum (page 8009) 192 32 (-54643) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8009x7_8 : Sum (page 8009) 224 32 60330 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8009x8_9 : Sum (page 8009) 256 6 (-37377) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8009x7_9 : Sum (page 8009) 224 38 22953 := join (a:=224) (n:=32) (m:=6) (z:=60330) (w:=(-37377)) p8009x7_8 p8009x8_9
private theorem p8009x6_9 : Sum (page 8009) 192 70 (-31690) := join (a:=192) (n:=32) (m:=38) (z:=(-54643)) (w:=22953) p8009x6_7 p8009x7_9
private theorem p8009x4_9 : Sum (page 8009) 128 134 (-15273) := join (a:=128) (n:=64) (m:=70) (z:=16417) (w:=(-31690)) p8009x4_6 p8009x6_9
private theorem p8009x0_9 : Sum (page 8009) 0 262 (-27386) := join (a:=0) (n:=128) (m:=134) (z:=(-12113)) (w:=(-15273)) p8009x0_4 p8009x4_9
private theorem r8009 : Mixed 8009 8010 := rect_one (certify (K:=465) (blocks:=262) (s:=1347) (t:=(-27386)) (by decide +kernel) s8009x0_3 p8009x0_9 (by decide +kernel))
private theorem g8009 : Mixed 8010 8011 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s8011x0_1 : Sum (candidate 8011) 1 192 2080 := checked (by decide +kernel)
private theorem s8011x1_2 : Sum (candidate 8011) 193 192 (-7485) := checked (by decide +kernel)
private theorem s8011x2_3 : Sum (candidate 8011) 385 81 6806 := checked (by decide +kernel)
private theorem s8011x1_3 : Sum (candidate 8011) 193 273 (-679) := join (a:=193) (n:=192) (m:=81) (z:=(-7485)) (w:=6806) s8011x1_2 s8011x2_3
private theorem s8011x0_3 : Sum (candidate 8011) 1 465 1401 := join (a:=1) (n:=192) (m:=273) (z:=2080) (w:=(-679)) s8011x0_1 s8011x1_3
private theorem p8011x0_1 : Sum (page 8011) 0 32 114958 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8011x1_2 : Sum (page 8011) 32 32 (-92651) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8011x0_2 : Sum (page 8011) 0 64 22307 := join (a:=0) (n:=32) (m:=32) (z:=114958) (w:=(-92651)) p8011x0_1 p8011x1_2
private theorem p8011x2_3 : Sum (page 8011) 64 32 (-118317) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8011x3_4 : Sum (page 8011) 96 32 83913 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8011x2_4 : Sum (page 8011) 64 64 (-34404) := join (a:=64) (n:=32) (m:=32) (z:=(-118317)) (w:=83913) p8011x2_3 p8011x3_4
private theorem p8011x0_4 : Sum (page 8011) 0 128 (-12097) := join (a:=0) (n:=64) (m:=64) (z:=22307) (w:=(-34404)) p8011x0_2 p8011x2_4
private theorem p8011x4_5 : Sum (page 8011) 128 32 12491 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8011x5_6 : Sum (page 8011) 160 32 3969 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8011x4_6 : Sum (page 8011) 128 64 16460 := join (a:=128) (n:=32) (m:=32) (z:=12491) (w:=3969) p8011x4_5 p8011x5_6
private theorem p8011x6_7 : Sum (page 8011) 192 32 (-54722) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8011x7_8 : Sum (page 8011) 224 32 60320 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8011x8_9 : Sum (page 8011) 256 6 (-37401) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8011x7_9 : Sum (page 8011) 224 38 22919 := join (a:=224) (n:=32) (m:=6) (z:=60320) (w:=(-37401)) p8011x7_8 p8011x8_9
private theorem p8011x6_9 : Sum (page 8011) 192 70 (-31803) := join (a:=192) (n:=32) (m:=38) (z:=(-54722)) (w:=22919) p8011x6_7 p8011x7_9
private theorem p8011x4_9 : Sum (page 8011) 128 134 (-15343) := join (a:=128) (n:=64) (m:=70) (z:=16460) (w:=(-31803)) p8011x4_6 p8011x6_9
private theorem p8011x0_9 : Sum (page 8011) 0 262 (-27440) := join (a:=0) (n:=128) (m:=134) (z:=(-12097)) (w:=(-15343)) p8011x0_4 p8011x4_9
private theorem r8011 : Mixed 8011 8012 := rect_one (certify (K:=465) (blocks:=262) (s:=1401) (t:=(-27440)) (by decide +kernel) s8011x0_3 p8011x0_9 (by decide +kernel))
private theorem g8011 : Mixed 8012 8017 := from_sparse (skip_interval (n:=5) (w:=0x10028080604) (by decide +kernel))
private theorem s8017x0_1 : Sum (candidate 8017) 1 192 2026 := checked (by decide +kernel)
private theorem s8017x1_2 : Sum (candidate 8017) 193 192 (-7564) := checked (by decide +kernel)
private theorem s8017x2_3 : Sum (candidate 8017) 385 80 6795 := checked (by decide +kernel)
private theorem s8017x1_3 : Sum (candidate 8017) 193 272 (-769) := join (a:=193) (n:=192) (m:=80) (z:=(-7564)) (w:=6795) s8017x1_2 s8017x2_3
private theorem s8017x0_3 : Sum (candidate 8017) 1 464 1257 := join (a:=1) (n:=192) (m:=272) (z:=2026) (w:=(-769)) s8017x0_1 s8017x1_3
private theorem p8017x0_1 : Sum (page 8017) 0 32 114883 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8017x1_2 : Sum (page 8017) 32 32 (-92659) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8017x0_2 : Sum (page 8017) 0 64 22224 := join (a:=0) (n:=32) (m:=32) (z:=114883) (w:=(-92659)) p8017x0_1 p8017x1_2
private theorem p8017x2_3 : Sum (page 8017) 64 32 (-118230) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8017x3_4 : Sum (page 8017) 96 32 83913 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8017x2_4 : Sum (page 8017) 64 64 (-34317) := join (a:=64) (n:=32) (m:=32) (z:=(-118230)) (w:=83913) p8017x2_3 p8017x3_4
private theorem p8017x0_4 : Sum (page 8017) 0 128 (-12093) := join (a:=0) (n:=64) (m:=64) (z:=22224) (w:=(-34317)) p8017x0_2 p8017x2_4
private theorem p8017x4_5 : Sum (page 8017) 128 32 12375 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8017x5_6 : Sum (page 8017) 160 32 4073 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8017x4_6 : Sum (page 8017) 128 64 16448 := join (a:=128) (n:=32) (m:=32) (z:=12375) (w:=4073) p8017x4_5 p8017x5_6
private theorem p8017x6_7 : Sum (page 8017) 192 32 (-54576) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8017x7_8 : Sum (page 8017) 224 32 60326 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8017x8_9 : Sum (page 8017) 256 6 (-37345) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8017x7_9 : Sum (page 8017) 224 38 22981 := join (a:=224) (n:=32) (m:=6) (z:=60326) (w:=(-37345)) p8017x7_8 p8017x8_9
private theorem p8017x6_9 : Sum (page 8017) 192 70 (-31595) := join (a:=192) (n:=32) (m:=38) (z:=(-54576)) (w:=22981) p8017x6_7 p8017x7_9
private theorem p8017x4_9 : Sum (page 8017) 128 134 (-15147) := join (a:=128) (n:=64) (m:=70) (z:=16448) (w:=(-31595)) p8017x4_6 p8017x6_9
private theorem p8017x0_9 : Sum (page 8017) 0 262 (-27240) := join (a:=0) (n:=128) (m:=134) (z:=(-12093)) (w:=(-15147)) p8017x0_4 p8017x4_9
private theorem r8017 : Mixed 8017 8018 := rect_one (certify (K:=464) (blocks:=262) (s:=1257) (t:=(-27240)) (by decide +kernel) s8017x0_3 p8017x0_9 (by decide +kernel))
private theorem g8017 : Mixed 8018 8039 := from_sparse (skip_interval (n:=21) (w:=0x2048100a020e8800602038102e02018208e02068101602) (by decide +kernel))
private theorem s8039x0_1 : Sum (candidate 8039) 1 192 2327 := checked (by decide +kernel)
private theorem s8039x1_2 : Sum (candidate 8039) 193 192 (-7865) := checked (by decide +kernel)
private theorem s8039x2_3 : Sum (candidate 8039) 385 79 6795 := checked (by decide +kernel)
private theorem s8039x1_3 : Sum (candidate 8039) 193 271 (-1070) := join (a:=193) (n:=192) (m:=79) (z:=(-7865)) (w:=6795) s8039x1_2 s8039x2_3
private theorem s8039x0_3 : Sum (candidate 8039) 1 463 1257 := join (a:=1) (n:=192) (m:=271) (z:=2327) (w:=(-1070)) s8039x0_1 s8039x1_3
private theorem p8039x0_1 : Sum (page 8039) 0 32 114563 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8039x1_2 : Sum (page 8039) 32 32 (-92249) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8039x0_2 : Sum (page 8039) 0 64 22314 := join (a:=0) (n:=32) (m:=32) (z:=114563) (w:=(-92249)) p8039x0_1 p8039x1_2
private theorem p8039x2_3 : Sum (page 8039) 64 32 (-117916) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8039x3_4 : Sum (page 8039) 96 32 83627 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8039x2_4 : Sum (page 8039) 64 64 (-34289) := join (a:=64) (n:=32) (m:=32) (z:=(-117916)) (w:=83627) p8039x2_3 p8039x3_4
private theorem p8039x0_4 : Sum (page 8039) 0 128 (-11975) := join (a:=0) (n:=64) (m:=64) (z:=22314) (w:=(-34289)) p8039x0_2 p8039x2_4
private theorem p8039x4_5 : Sum (page 8039) 128 32 12336 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8039x5_6 : Sum (page 8039) 160 32 4087 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8039x4_6 : Sum (page 8039) 128 64 16423 := join (a:=128) (n:=32) (m:=32) (z:=12336) (w:=4087) p8039x4_5 p8039x5_6
private theorem p8039x6_7 : Sum (page 8039) 192 32 (-54532) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8039x7_8 : Sum (page 8039) 224 32 60130 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8039x8_9 : Sum (page 8039) 256 6 (-37230) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8039x7_9 : Sum (page 8039) 224 38 22900 := join (a:=224) (n:=32) (m:=6) (z:=60130) (w:=(-37230)) p8039x7_8 p8039x8_9
private theorem p8039x6_9 : Sum (page 8039) 192 70 (-31632) := join (a:=192) (n:=32) (m:=38) (z:=(-54532)) (w:=22900) p8039x6_7 p8039x7_9
private theorem p8039x4_9 : Sum (page 8039) 128 134 (-15209) := join (a:=128) (n:=64) (m:=70) (z:=16423) (w:=(-31632)) p8039x4_6 p8039x6_9
private theorem p8039x0_9 : Sum (page 8039) 0 262 (-27184) := join (a:=0) (n:=128) (m:=134) (z:=(-11975)) (w:=(-15209)) p8039x0_4 p8039x4_9
private theorem r8039 : Mixed 8039 8040 := rect_one (certify (K:=463) (blocks:=262) (s:=1257) (t:=(-27184)) (by decide +kernel) s8039x0_3 p8039x0_9 (by decide +kernel))
private theorem g8039 : Mixed 8040 8053 := from_sparse (skip_interval (n:=13) (w:=0x4298080610068080a04018081608) (by decide +kernel))
private theorem s8053x0_1 : Sum (candidate 8053) 1 192 2184 := checked (by decide +kernel)
private theorem s8053x1_2 : Sum (candidate 8053) 193 192 (-7731) := checked (by decide +kernel)
private theorem s8053x2_3 : Sum (candidate 8053) 385 78 6786 := checked (by decide +kernel)
private theorem s8053x1_3 : Sum (candidate 8053) 193 270 (-945) := join (a:=193) (n:=192) (m:=78) (z:=(-7731)) (w:=6786) s8053x1_2 s8053x2_3
private theorem s8053x0_3 : Sum (candidate 8053) 1 462 1239 := join (a:=1) (n:=192) (m:=270) (z:=2184) (w:=(-945)) s8053x0_1 s8053x1_3
private theorem p8053x0_1 : Sum (page 8053) 0 32 114398 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8053x1_2 : Sum (page 8053) 32 32 (-92182) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8053x0_2 : Sum (page 8053) 0 64 22216 := join (a:=0) (n:=32) (m:=32) (z:=114398) (w:=(-92182)) p8053x0_1 p8053x1_2
private theorem p8053x2_3 : Sum (page 8053) 64 32 (-117791) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8053x3_4 : Sum (page 8053) 96 32 83513 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8053x2_4 : Sum (page 8053) 64 64 (-34278) := join (a:=64) (n:=32) (m:=32) (z:=(-117791)) (w:=83513) p8053x2_3 p8053x3_4
private theorem p8053x0_4 : Sum (page 8053) 0 128 (-12062) := join (a:=0) (n:=64) (m:=64) (z:=22216) (w:=(-34278)) p8053x0_2 p8053x2_4
private theorem p8053x4_5 : Sum (page 8053) 128 32 12515 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8053x5_6 : Sum (page 8053) 160 32 4076 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8053x4_6 : Sum (page 8053) 128 64 16591 := join (a:=128) (n:=32) (m:=32) (z:=12515) (w:=4076) p8053x4_5 p8053x5_6
private theorem p8053x6_7 : Sum (page 8053) 192 32 (-54465) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8053x7_8 : Sum (page 8053) 224 32 59997 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8053x8_9 : Sum (page 8053) 256 6 (-37171) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8053x7_9 : Sum (page 8053) 224 38 22826 := join (a:=224) (n:=32) (m:=6) (z:=59997) (w:=(-37171)) p8053x7_8 p8053x8_9
private theorem p8053x6_9 : Sum (page 8053) 192 70 (-31639) := join (a:=192) (n:=32) (m:=38) (z:=(-54465)) (w:=22826) p8053x6_7 p8053x7_9
private theorem p8053x4_9 : Sum (page 8053) 128 134 (-15048) := join (a:=128) (n:=64) (m:=70) (z:=16591) (w:=(-31639)) p8053x4_6 p8053x6_9
private theorem p8053x0_9 : Sum (page 8053) 0 262 (-27110) := join (a:=0) (n:=128) (m:=134) (z:=(-12062)) (w:=(-15048)) p8053x0_4 p8053x4_9
private theorem r8053 : Mixed 8053 8054 := rect_one (certify (K:=462) (blocks:=262) (s:=1239) (t:=(-27110)) (by decide +kernel) s8053x0_3 p8053x0_9 (by decide +kernel))
private theorem g8053 : Mixed 8054 8059 := from_sparse (skip_interval (n:=5) (w:=0x2038201202) (by decide +kernel))
private theorem s8059x0_1 : Sum (candidate 8059) 1 192 2271 := checked (by decide +kernel)
private theorem s8059x1_2 : Sum (candidate 8059) 193 192 (-7845) := checked (by decide +kernel)
private theorem s8059x2_3 : Sum (candidate 8059) 385 78 6808 := checked (by decide +kernel)
private theorem s8059x1_3 : Sum (candidate 8059) 193 270 (-1037) := join (a:=193) (n:=192) (m:=78) (z:=(-7845)) (w:=6808) s8059x1_2 s8059x2_3
private theorem s8059x0_3 : Sum (candidate 8059) 1 462 1234 := join (a:=1) (n:=192) (m:=270) (z:=2271) (w:=(-1037)) s8059x0_1 s8059x1_3
private theorem p8059x0_1 : Sum (page 8059) 0 32 114293 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8059x1_2 : Sum (page 8059) 32 32 (-92152) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8059x0_2 : Sum (page 8059) 0 64 22141 := join (a:=0) (n:=32) (m:=32) (z:=114293) (w:=(-92152)) p8059x0_1 p8059x1_2
private theorem p8059x2_3 : Sum (page 8059) 64 32 (-117689) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8059x3_4 : Sum (page 8059) 96 32 83452 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8059x2_4 : Sum (page 8059) 64 64 (-34237) := join (a:=64) (n:=32) (m:=32) (z:=(-117689)) (w:=83452) p8059x2_3 p8059x3_4
private theorem p8059x0_4 : Sum (page 8059) 0 128 (-12096) := join (a:=0) (n:=64) (m:=64) (z:=22141) (w:=(-34237)) p8059x0_2 p8059x2_4
private theorem p8059x4_5 : Sum (page 8059) 128 32 12390 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8059x5_6 : Sum (page 8059) 160 32 4018 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8059x4_6 : Sum (page 8059) 128 64 16408 := join (a:=128) (n:=32) (m:=32) (z:=12390) (w:=4018) p8059x4_5 p8059x5_6
private theorem p8059x6_7 : Sum (page 8059) 192 32 (-54304) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8059x7_8 : Sum (page 8059) 224 32 60020 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8059x8_9 : Sum (page 8059) 256 6 (-37133) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8059x7_9 : Sum (page 8059) 224 38 22887 := join (a:=224) (n:=32) (m:=6) (z:=60020) (w:=(-37133)) p8059x7_8 p8059x8_9
private theorem p8059x6_9 : Sum (page 8059) 192 70 (-31417) := join (a:=192) (n:=32) (m:=38) (z:=(-54304)) (w:=22887) p8059x6_7 p8059x7_9
private theorem p8059x4_9 : Sum (page 8059) 128 134 (-15009) := join (a:=128) (n:=64) (m:=70) (z:=16408) (w:=(-31417)) p8059x4_6 p8059x6_9
private theorem p8059x0_9 : Sum (page 8059) 0 262 (-27105) := join (a:=0) (n:=128) (m:=134) (z:=(-12096)) (w:=(-15009)) p8059x0_4 p8059x4_9
private theorem r8059 : Mixed 8059 8060 := rect_one (certify (K:=462) (blocks:=262) (s:=1234) (t:=(-27105)) (by decide +kernel) s8059x0_3 p8059x0_9 (by decide +kernel))
private theorem g8059 : Mixed 8060 8069 := from_sparse (skip_interval (n:=9) (w:=0x4018080a3f058080604) (by decide +kernel))
private theorem s8069x0_1 : Sum (candidate 8069) 1 192 2434 := checked (by decide +kernel)
private theorem s8069x1_2 : Sum (candidate 8069) 193 192 (-7780) := checked (by decide +kernel)
private theorem s8069x2_3 : Sum (candidate 8069) 385 79 6657 := checked (by decide +kernel)
private theorem s8069x1_3 : Sum (candidate 8069) 193 271 (-1123) := join (a:=193) (n:=192) (m:=79) (z:=(-7780)) (w:=6657) s8069x1_2 s8069x2_3
private theorem s8069x0_3 : Sum (candidate 8069) 1 463 1311 := join (a:=1) (n:=192) (m:=271) (z:=2434) (w:=(-1123)) s8069x0_1 s8069x1_3
private theorem p8069x0_1 : Sum (page 8069) 0 32 114125 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8069x1_2 : Sum (page 8069) 32 32 (-91985) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8069x0_2 : Sum (page 8069) 0 64 22140 := join (a:=0) (n:=32) (m:=32) (z:=114125) (w:=(-91985)) p8069x0_1 p8069x1_2
private theorem p8069x2_3 : Sum (page 8069) 64 32 (-117526) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8069x3_4 : Sum (page 8069) 96 32 83325 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8069x2_4 : Sum (page 8069) 64 64 (-34201) := join (a:=64) (n:=32) (m:=32) (z:=(-117526)) (w:=83325) p8069x2_3 p8069x3_4
private theorem p8069x0_4 : Sum (page 8069) 0 128 (-12061) := join (a:=0) (n:=64) (m:=64) (z:=22140) (w:=(-34201)) p8069x0_2 p8069x2_4
private theorem p8069x4_5 : Sum (page 8069) 128 32 12386 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8069x5_6 : Sum (page 8069) 160 32 3989 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8069x4_6 : Sum (page 8069) 128 64 16375 := join (a:=128) (n:=32) (m:=32) (z:=12386) (w:=3989) p8069x4_5 p8069x5_6
private theorem p8069x6_7 : Sum (page 8069) 192 32 (-54306) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8069x7_8 : Sum (page 8069) 224 32 59894 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8069x8_9 : Sum (page 8069) 256 5 (-10749) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8069x7_9 : Sum (page 8069) 224 37 49145 := join (a:=224) (n:=32) (m:=5) (z:=59894) (w:=(-10749)) p8069x7_8 p8069x8_9
private theorem p8069x6_9 : Sum (page 8069) 192 69 (-5161) := join (a:=192) (n:=32) (m:=37) (z:=(-54306)) (w:=49145) p8069x6_7 p8069x7_9
private theorem p8069x4_9 : Sum (page 8069) 128 133 11214 := join (a:=128) (n:=64) (m:=69) (z:=16375) (w:=(-5161)) p8069x4_6 p8069x6_9
private theorem p8069x0_9 : Sum (page 8069) 0 261 (-847) := join (a:=0) (n:=128) (m:=133) (z:=(-12061)) (w:=11214) p8069x0_4 p8069x4_9
private theorem r8069 : Mixed 8069 8070 := rect_one (certify (K:=463) (blocks:=261) (s:=1311) (t:=(-847)) (by decide +kernel) s8069x0_3 p8069x0_9 (by decide +kernel))
private theorem g8069 : Mixed 8070 8081 := from_sparse (skip_interval (n:=11) (w:=0x4006021481032020d8200e02) (by decide +kernel))
private theorem s8081x0_1 : Sum (candidate 8081) 1 192 2401 := checked (by decide +kernel)
private theorem s8081x1_2 : Sum (candidate 8081) 193 192 (-7718) := checked (by decide +kernel)
private theorem s8081x2_3 : Sum (candidate 8081) 385 79 6663 := checked (by decide +kernel)
private theorem s8081x1_3 : Sum (candidate 8081) 193 271 (-1055) := join (a:=193) (n:=192) (m:=79) (z:=(-7718)) (w:=6663) s8081x1_2 s8081x2_3
private theorem s8081x0_3 : Sum (candidate 8081) 1 463 1346 := join (a:=1) (n:=192) (m:=271) (z:=2401) (w:=(-1055)) s8081x0_1 s8081x1_3
private theorem p8081x0_1 : Sum (page 8081) 0 32 113981 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8081x1_2 : Sum (page 8081) 32 32 (-91884) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8081x0_2 : Sum (page 8081) 0 64 22097 := join (a:=0) (n:=32) (m:=32) (z:=113981) (w:=(-91884)) p8081x0_1 p8081x1_2
private theorem p8081x2_3 : Sum (page 8081) 64 32 (-117323) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8081x3_4 : Sum (page 8081) 96 32 83253 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8081x2_4 : Sum (page 8081) 64 64 (-34070) := join (a:=64) (n:=32) (m:=32) (z:=(-117323)) (w:=83253) p8081x2_3 p8081x3_4
private theorem p8081x0_4 : Sum (page 8081) 0 128 (-11973) := join (a:=0) (n:=64) (m:=64) (z:=22097) (w:=(-34070)) p8081x0_2 p8081x2_4
private theorem p8081x4_5 : Sum (page 8081) 128 32 12351 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8081x5_6 : Sum (page 8081) 160 32 3979 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8081x4_6 : Sum (page 8081) 128 64 16330 := join (a:=128) (n:=32) (m:=32) (z:=12351) (w:=3979) p8081x4_5 p8081x5_6
private theorem p8081x6_7 : Sum (page 8081) 192 32 (-54290) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8081x7_8 : Sum (page 8081) 224 32 59792 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8081x8_9 : Sum (page 8081) 256 5 (-10741) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8081x7_9 : Sum (page 8081) 224 37 49051 := join (a:=224) (n:=32) (m:=5) (z:=59792) (w:=(-10741)) p8081x7_8 p8081x8_9
private theorem p8081x6_9 : Sum (page 8081) 192 69 (-5239) := join (a:=192) (n:=32) (m:=37) (z:=(-54290)) (w:=49051) p8081x6_7 p8081x7_9
private theorem p8081x4_9 : Sum (page 8081) 128 133 11091 := join (a:=128) (n:=64) (m:=69) (z:=16330) (w:=(-5239)) p8081x4_6 p8081x6_9
private theorem p8081x0_9 : Sum (page 8081) 0 261 (-882) := join (a:=0) (n:=128) (m:=133) (z:=(-11973)) (w:=11091) p8081x0_4 p8081x4_9
private theorem r8081 : Mixed 8081 8082 := rect_one (certify (K:=463) (blocks:=261) (s:=1346) (t:=(-882)) (by decide +kernel) s8081x0_3 p8081x0_9 (by decide +kernel))
private theorem g8081 : Mixed 8082 8087 := from_sparse (skip_interval (n:=5) (w:=0x2018107602) (by decide +kernel))
private theorem s8087x0_1 : Sum (candidate 8087) 1 192 2398 := checked (by decide +kernel)
private theorem s8087x1_2 : Sum (candidate 8087) 193 192 (-7792) := checked (by decide +kernel)
private theorem s8087x2_3 : Sum (candidate 8087) 385 78 6648 := checked (by decide +kernel)
private theorem s8087x1_3 : Sum (candidate 8087) 193 270 (-1144) := join (a:=193) (n:=192) (m:=78) (z:=(-7792)) (w:=6648) s8087x1_2 s8087x2_3
private theorem s8087x0_3 : Sum (candidate 8087) 1 462 1254 := join (a:=1) (n:=192) (m:=270) (z:=2398) (w:=(-1144)) s8087x0_1 s8087x1_3
private theorem p8087x0_1 : Sum (page 8087) 0 32 113893 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8087x1_2 : Sum (page 8087) 32 32 (-91816) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8087x0_2 : Sum (page 8087) 0 64 22077 := join (a:=0) (n:=32) (m:=32) (z:=113893) (w:=(-91816)) p8087x0_1 p8087x1_2
private theorem p8087x2_3 : Sum (page 8087) 64 32 (-117248) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8087x3_4 : Sum (page 8087) 96 32 83177 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8087x2_4 : Sum (page 8087) 64 64 (-34071) := join (a:=64) (n:=32) (m:=32) (z:=(-117248)) (w:=83177) p8087x2_3 p8087x3_4
private theorem p8087x0_4 : Sum (page 8087) 0 128 (-11994) := join (a:=0) (n:=64) (m:=64) (z:=22077) (w:=(-34071)) p8087x0_2 p8087x2_4
private theorem p8087x4_5 : Sum (page 8087) 128 32 12324 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8087x5_6 : Sum (page 8087) 160 32 3985 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8087x4_6 : Sum (page 8087) 128 64 16309 := join (a:=128) (n:=32) (m:=32) (z:=12324) (w:=3985) p8087x4_5 p8087x5_6
private theorem p8087x6_7 : Sum (page 8087) 192 32 (-54094) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8087x7_8 : Sum (page 8087) 224 32 59715 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8087x8_9 : Sum (page 8087) 256 5 (-10727) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8087x7_9 : Sum (page 8087) 224 37 48988 := join (a:=224) (n:=32) (m:=5) (z:=59715) (w:=(-10727)) p8087x7_8 p8087x8_9
private theorem p8087x6_9 : Sum (page 8087) 192 69 (-5106) := join (a:=192) (n:=32) (m:=37) (z:=(-54094)) (w:=48988) p8087x6_7 p8087x7_9
private theorem p8087x4_9 : Sum (page 8087) 128 133 11203 := join (a:=128) (n:=64) (m:=69) (z:=16309) (w:=(-5106)) p8087x4_6 p8087x6_9
private theorem p8087x0_9 : Sum (page 8087) 0 261 (-791) := join (a:=0) (n:=128) (m:=133) (z:=(-11994)) (w:=11203) p8087x0_4 p8087x4_9
private theorem r8087 : Mixed 8087 8088 := rect_one (certify (K:=462) (blocks:=261) (s:=1254) (t:=(-791)) (by decide +kernel) s8087x0_3 p8087x0_9 (by decide +kernel))
private theorem g8087 : Mixed 8088 8089 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s8089x0_1 : Sum (candidate 8089) 1 192 2175 := checked (by decide +kernel)
private theorem s8089x1_2 : Sum (candidate 8089) 193 192 (-7925) := checked (by decide +kernel)
private theorem s8089x2_3 : Sum (candidate 8089) 385 78 6636 := checked (by decide +kernel)
private theorem s8089x1_3 : Sum (candidate 8089) 193 270 (-1289) := join (a:=193) (n:=192) (m:=78) (z:=(-7925)) (w:=6636) s8089x1_2 s8089x2_3
private theorem s8089x0_3 : Sum (candidate 8089) 1 462 886 := join (a:=1) (n:=192) (m:=270) (z:=2175) (w:=(-1289)) s8089x0_1 s8089x1_3
private theorem p8089x0_1 : Sum (page 8089) 0 32 113920 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8089x1_2 : Sum (page 8089) 32 32 (-91701) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8089x0_2 : Sum (page 8089) 0 64 22219 := join (a:=0) (n:=32) (m:=32) (z:=113920) (w:=(-91701)) p8089x0_1 p8089x1_2
private theorem p8089x2_3 : Sum (page 8089) 64 32 (-117212) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8089x3_4 : Sum (page 8089) 96 32 83126 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8089x2_4 : Sum (page 8089) 64 64 (-34086) := join (a:=64) (n:=32) (m:=32) (z:=(-117212)) (w:=83126) p8089x2_3 p8089x3_4
private theorem p8089x0_4 : Sum (page 8089) 0 128 (-11867) := join (a:=0) (n:=64) (m:=64) (z:=22219) (w:=(-34086)) p8089x0_2 p8089x2_4
private theorem p8089x4_5 : Sum (page 8089) 128 32 12363 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8089x5_6 : Sum (page 8089) 160 32 4084 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8089x4_6 : Sum (page 8089) 128 64 16447 := join (a:=128) (n:=32) (m:=32) (z:=12363) (w:=4084) p8089x4_5 p8089x5_6
private theorem p8089x6_7 : Sum (page 8089) 192 32 (-54072) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8089x7_8 : Sum (page 8089) 224 32 59781 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8089x8_9 : Sum (page 8089) 256 5 (-10712) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8089x7_9 : Sum (page 8089) 224 37 49069 := join (a:=224) (n:=32) (m:=5) (z:=59781) (w:=(-10712)) p8089x7_8 p8089x8_9
private theorem p8089x6_9 : Sum (page 8089) 192 69 (-5003) := join (a:=192) (n:=32) (m:=37) (z:=(-54072)) (w:=49069) p8089x6_7 p8089x7_9
private theorem p8089x4_9 : Sum (page 8089) 128 133 11444 := join (a:=128) (n:=64) (m:=69) (z:=16447) (w:=(-5003)) p8089x4_6 p8089x6_9
private theorem p8089x0_9 : Sum (page 8089) 0 261 (-423) := join (a:=0) (n:=128) (m:=133) (z:=(-11867)) (w:=11444) p8089x0_4 p8089x4_9
private theorem r8089 : Mixed 8089 8090 := rect_one (certify (K:=462) (blocks:=261) (s:=886) (t:=(-423)) (by decide +kernel) s8089x0_3 p8089x0_9 (by decide +kernel))
private theorem g8089 : Mixed 8090 8093 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s8093x0_1 : Sum (candidate 8093) 1 192 2243 := checked (by decide +kernel)
private theorem s8093x1_2 : Sum (candidate 8093) 193 192 (-7665) := checked (by decide +kernel)
private theorem s8093x2_3 : Sum (candidate 8093) 385 78 6642 := checked (by decide +kernel)
private theorem s8093x1_3 : Sum (candidate 8093) 193 270 (-1023) := join (a:=193) (n:=192) (m:=78) (z:=(-7665)) (w:=6642) s8093x1_2 s8093x2_3
private theorem s8093x0_3 : Sum (candidate 8093) 1 462 1220 := join (a:=1) (n:=192) (m:=270) (z:=2243) (w:=(-1023)) s8093x0_1 s8093x1_3
private theorem p8093x0_1 : Sum (page 8093) 0 32 113821 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8093x1_2 : Sum (page 8093) 32 32 (-91653) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8093x0_2 : Sum (page 8093) 0 64 22168 := join (a:=0) (n:=32) (m:=32) (z:=113821) (w:=(-91653)) p8093x0_1 p8093x1_2
private theorem p8093x2_3 : Sum (page 8093) 64 32 (-117138) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8093x3_4 : Sum (page 8093) 96 32 83079 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8093x2_4 : Sum (page 8093) 64 64 (-34059) := join (a:=64) (n:=32) (m:=32) (z:=(-117138)) (w:=83079) p8093x2_3 p8093x3_4
private theorem p8093x0_4 : Sum (page 8093) 0 128 (-11891) := join (a:=0) (n:=64) (m:=64) (z:=22168) (w:=(-34059)) p8093x0_2 p8093x2_4
private theorem p8093x4_5 : Sum (page 8093) 128 32 12305 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8093x5_6 : Sum (page 8093) 160 32 3955 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8093x4_6 : Sum (page 8093) 128 64 16260 := join (a:=128) (n:=32) (m:=32) (z:=12305) (w:=3955) p8093x4_5 p8093x5_6
private theorem p8093x6_7 : Sum (page 8093) 192 32 (-54169) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8093x7_8 : Sum (page 8093) 224 32 59757 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8093x8_9 : Sum (page 8093) 256 5 (-10714) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8093x7_9 : Sum (page 8093) 224 37 49043 := join (a:=224) (n:=32) (m:=5) (z:=59757) (w:=(-10714)) p8093x7_8 p8093x8_9
private theorem p8093x6_9 : Sum (page 8093) 192 69 (-5126) := join (a:=192) (n:=32) (m:=37) (z:=(-54169)) (w:=49043) p8093x6_7 p8093x7_9
private theorem p8093x4_9 : Sum (page 8093) 128 133 11134 := join (a:=128) (n:=64) (m:=69) (z:=16260) (w:=(-5126)) p8093x4_6 p8093x6_9
private theorem p8093x0_9 : Sum (page 8093) 0 261 (-757) := join (a:=0) (n:=128) (m:=133) (z:=(-11891)) (w:=11134) p8093x0_4 p8093x4_9
private theorem r8093 : Mixed 8093 8094 := rect_one (certify (K:=462) (blocks:=261) (s:=1220) (t:=(-757)) (by decide +kernel) s8093x0_3 p8093x0_9 (by decide +kernel))
private theorem g8093 : Mixed 8094 8101 := from_sparse (skip_interval (n:=7) (w:=0x100e02018800a02) (by decide +kernel))
private theorem s8101x0_1 : Sum (candidate 8101) 1 192 2289 := checked (by decide +kernel)
private theorem s8101x1_2 : Sum (candidate 8101) 193 192 (-7816) := checked (by decide +kernel)
private theorem s8101x2_3 : Sum (candidate 8101) 385 77 6658 := checked (by decide +kernel)
private theorem s8101x1_3 : Sum (candidate 8101) 193 269 (-1158) := join (a:=193) (n:=192) (m:=77) (z:=(-7816)) (w:=6658) s8101x1_2 s8101x2_3
private theorem s8101x0_3 : Sum (candidate 8101) 1 461 1131 := join (a:=1) (n:=192) (m:=269) (z:=2289) (w:=(-1158)) s8101x0_1 s8101x1_3
private theorem p8101x0_1 : Sum (page 8101) 0 32 113714 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8101x1_2 : Sum (page 8101) 32 32 (-91618) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8101x0_2 : Sum (page 8101) 0 64 22096 := join (a:=0) (n:=32) (m:=32) (z:=113714) (w:=(-91618)) p8101x0_1 p8101x1_2
private theorem p8101x2_3 : Sum (page 8101) 64 32 (-117060) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8101x3_4 : Sum (page 8101) 96 32 83041 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8101x2_4 : Sum (page 8101) 64 64 (-34019) := join (a:=64) (n:=32) (m:=32) (z:=(-117060)) (w:=83041) p8101x2_3 p8101x3_4
private theorem p8101x0_4 : Sum (page 8101) 0 128 (-11923) := join (a:=0) (n:=64) (m:=64) (z:=22096) (w:=(-34019)) p8101x0_2 p8101x2_4
private theorem p8101x4_5 : Sum (page 8101) 128 32 12293 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8101x5_6 : Sum (page 8101) 160 32 4075 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8101x4_6 : Sum (page 8101) 128 64 16368 := join (a:=128) (n:=32) (m:=32) (z:=12293) (w:=4075) p8101x4_5 p8101x5_6
private theorem p8101x6_7 : Sum (page 8101) 192 32 (-54042) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8101x7_8 : Sum (page 8101) 224 32 59612 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8101x8_9 : Sum (page 8101) 256 5 (-10684) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8101x7_9 : Sum (page 8101) 224 37 48928 := join (a:=224) (n:=32) (m:=5) (z:=59612) (w:=(-10684)) p8101x7_8 p8101x8_9
private theorem p8101x6_9 : Sum (page 8101) 192 69 (-5114) := join (a:=192) (n:=32) (m:=37) (z:=(-54042)) (w:=48928) p8101x6_7 p8101x7_9
private theorem p8101x4_9 : Sum (page 8101) 128 133 11254 := join (a:=128) (n:=64) (m:=69) (z:=16368) (w:=(-5114)) p8101x4_6 p8101x6_9
private theorem p8101x0_9 : Sum (page 8101) 0 261 (-669) := join (a:=0) (n:=128) (m:=133) (z:=(-11923)) (w:=11254) p8101x0_4 p8101x4_9
private theorem r8101 : Mixed 8101 8102 := rect_one (certify (K:=461) (blocks:=261) (s:=1131) (t:=(-669)) (by decide +kernel) s8101x0_3 p8101x0_9 (by decide +kernel))
private theorem g8101 : Mixed 8102 8111 := from_sparse (skip_interval (n:=9) (w:=0x2048108602028200602) (by decide +kernel))
private theorem s8111x0_1 : Sum (candidate 8111) 1 192 2302 := checked (by decide +kernel)
private theorem s8111x1_2 : Sum (candidate 8111) 193 192 (-7841) := checked (by decide +kernel)
private theorem s8111x2_3 : Sum (candidate 8111) 385 77 6690 := checked (by decide +kernel)
private theorem s8111x1_3 : Sum (candidate 8111) 193 269 (-1151) := join (a:=193) (n:=192) (m:=77) (z:=(-7841)) (w:=6690) s8111x1_2 s8111x2_3
private theorem s8111x0_3 : Sum (candidate 8111) 1 461 1151 := join (a:=1) (n:=192) (m:=269) (z:=2302) (w:=(-1151)) s8111x0_1 s8111x1_3
private theorem p8111x0_1 : Sum (page 8111) 0 32 113542 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8111x1_2 : Sum (page 8111) 32 32 (-91449) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8111x0_2 : Sum (page 8111) 0 64 22093 := join (a:=0) (n:=32) (m:=32) (z:=113542) (w:=(-91449)) p8111x0_1 p8111x1_2
private theorem p8111x2_3 : Sum (page 8111) 64 32 (-116898) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8111x3_4 : Sum (page 8111) 96 32 82934 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8111x2_4 : Sum (page 8111) 64 64 (-33964) := join (a:=64) (n:=32) (m:=32) (z:=(-116898)) (w:=82934) p8111x2_3 p8111x3_4
private theorem p8111x0_4 : Sum (page 8111) 0 128 (-11871) := join (a:=0) (n:=64) (m:=64) (z:=22093) (w:=(-33964)) p8111x0_2 p8111x2_4
private theorem p8111x4_5 : Sum (page 8111) 128 32 12244 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8111x5_6 : Sum (page 8111) 160 32 4076 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8111x4_6 : Sum (page 8111) 128 64 16320 := join (a:=128) (n:=32) (m:=32) (z:=12244) (w:=4076) p8111x4_5 p8111x5_6
private theorem p8111x6_7 : Sum (page 8111) 192 32 (-54015) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8111x7_8 : Sum (page 8111) 224 32 59558 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8111x8_9 : Sum (page 8111) 256 5 (-10681) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8111x7_9 : Sum (page 8111) 224 37 48877 := join (a:=224) (n:=32) (m:=5) (z:=59558) (w:=(-10681)) p8111x7_8 p8111x8_9
private theorem p8111x6_9 : Sum (page 8111) 192 69 (-5138) := join (a:=192) (n:=32) (m:=37) (z:=(-54015)) (w:=48877) p8111x6_7 p8111x7_9
private theorem p8111x4_9 : Sum (page 8111) 128 133 11182 := join (a:=128) (n:=64) (m:=69) (z:=16320) (w:=(-5138)) p8111x4_6 p8111x6_9
private theorem p8111x0_9 : Sum (page 8111) 0 261 (-689) := join (a:=0) (n:=128) (m:=133) (z:=(-11871)) (w:=11182) p8111x0_4 p8111x4_9
private theorem r8111 : Mixed 8111 8112 := rect_one (certify (K:=461) (blocks:=261) (s:=1151) (t:=(-689)) (by decide +kernel) s8111x0_3 p8111x0_9 (by decide +kernel))
private theorem g8111 : Mixed 8112 8117 := from_sparse (skip_interval (n:=5) (w:=0x4018080e10) (by decide +kernel))
private theorem s8117x0_1 : Sum (candidate 8117) 1 192 2228 := checked (by decide +kernel)
private theorem s8117x1_2 : Sum (candidate 8117) 193 192 (-7655) := checked (by decide +kernel)
private theorem s8117x2_3 : Sum (candidate 8117) 385 76 6629 := checked (by decide +kernel)
private theorem s8117x1_3 : Sum (candidate 8117) 193 268 (-1026) := join (a:=193) (n:=192) (m:=76) (z:=(-7655)) (w:=6629) s8117x1_2 s8117x2_3
private theorem s8117x0_3 : Sum (candidate 8117) 1 460 1202 := join (a:=1) (n:=192) (m:=268) (z:=2228) (w:=(-1026)) s8117x0_1 s8117x1_3
private theorem p8117x0_1 : Sum (page 8117) 0 32 113420 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8117x1_2 : Sum (page 8117) 32 32 (-91404) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8117x0_2 : Sum (page 8117) 0 64 22016 := join (a:=0) (n:=32) (m:=32) (z:=113420) (w:=(-91404)) p8117x0_1 p8117x1_2
private theorem p8117x2_3 : Sum (page 8117) 64 32 (-116867) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8117x3_4 : Sum (page 8117) 96 32 82786 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8117x2_4 : Sum (page 8117) 64 64 (-34081) := join (a:=64) (n:=32) (m:=32) (z:=(-116867)) (w:=82786) p8117x2_3 p8117x3_4
private theorem p8117x0_4 : Sum (page 8117) 0 128 (-12065) := join (a:=0) (n:=64) (m:=64) (z:=22016) (w:=(-34081)) p8117x0_2 p8117x2_4
private theorem p8117x4_5 : Sum (page 8117) 128 32 12344 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8117x5_6 : Sum (page 8117) 160 32 4017 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8117x4_6 : Sum (page 8117) 128 64 16361 := join (a:=128) (n:=32) (m:=32) (z:=12344) (w:=4017) p8117x4_5 p8117x5_6
private theorem p8117x6_7 : Sum (page 8117) 192 32 (-53875) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8117x7_8 : Sum (page 8117) 224 32 59506 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8117x8_9 : Sum (page 8117) 256 5 (-10668) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8117x7_9 : Sum (page 8117) 224 37 48838 := join (a:=224) (n:=32) (m:=5) (z:=59506) (w:=(-10668)) p8117x7_8 p8117x8_9
private theorem p8117x6_9 : Sum (page 8117) 192 69 (-5037) := join (a:=192) (n:=32) (m:=37) (z:=(-53875)) (w:=48838) p8117x6_7 p8117x7_9
private theorem p8117x4_9 : Sum (page 8117) 128 133 11324 := join (a:=128) (n:=64) (m:=69) (z:=16361) (w:=(-5037)) p8117x4_6 p8117x6_9
private theorem p8117x0_9 : Sum (page 8117) 0 261 (-741) := join (a:=0) (n:=128) (m:=133) (z:=(-12065)) (w:=11324) p8117x0_4 p8117x4_9
private theorem r8117 : Mixed 8117 8118 := rect_one (certify (K:=460) (blocks:=261) (s:=1202) (t:=(-741)) (by decide +kernel) s8117x0_3 p8117x0_9 (by decide +kernel))
private theorem g8117 : Mixed 8118 8123 := from_sparse (skip_interval (n:=5) (w:=0x2018202e02) (by decide +kernel))
private theorem s8123x0_1 : Sum (candidate 8123) 1 192 2407 := checked (by decide +kernel)
private theorem s8123x1_2 : Sum (candidate 8123) 193 192 (-7852) := checked (by decide +kernel)
private theorem s8123x2_3 : Sum (candidate 8123) 385 76 6528 := checked (by decide +kernel)
private theorem s8123x1_3 : Sum (candidate 8123) 193 268 (-1324) := join (a:=193) (n:=192) (m:=76) (z:=(-7852)) (w:=6528) s8123x1_2 s8123x2_3
private theorem s8123x0_3 : Sum (candidate 8123) 1 460 1083 := join (a:=1) (n:=192) (m:=268) (z:=2407) (w:=(-1324)) s8123x0_1 s8123x1_3
private theorem p8123x0_1 : Sum (page 8123) 0 32 113417 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8123x1_2 : Sum (page 8123) 32 32 (-91433) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8123x0_2 : Sum (page 8123) 0 64 21984 := join (a:=0) (n:=32) (m:=32) (z:=113417) (w:=(-91433)) p8123x0_1 p8123x1_2
private theorem p8123x2_3 : Sum (page 8123) 64 32 (-116808) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8123x3_4 : Sum (page 8123) 96 32 82817 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8123x2_4 : Sum (page 8123) 64 64 (-33991) := join (a:=64) (n:=32) (m:=32) (z:=(-116808)) (w:=82817) p8123x2_3 p8123x3_4
private theorem p8123x0_4 : Sum (page 8123) 0 128 (-12007) := join (a:=0) (n:=64) (m:=64) (z:=21984) (w:=(-33991)) p8123x0_2 p8123x2_4
private theorem p8123x4_5 : Sum (page 8123) 128 32 12277 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8123x5_6 : Sum (page 8123) 160 32 4123 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8123x4_6 : Sum (page 8123) 128 64 16400 := join (a:=128) (n:=32) (m:=32) (z:=12277) (w:=4123) p8123x4_5 p8123x5_6
private theorem p8123x6_7 : Sum (page 8123) 192 32 (-53894) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8123x7_8 : Sum (page 8123) 224 32 59551 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8123x8_9 : Sum (page 8123) 256 5 (-10672) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8123x7_9 : Sum (page 8123) 224 37 48879 := join (a:=224) (n:=32) (m:=5) (z:=59551) (w:=(-10672)) p8123x7_8 p8123x8_9
private theorem p8123x6_9 : Sum (page 8123) 192 69 (-5015) := join (a:=192) (n:=32) (m:=37) (z:=(-53894)) (w:=48879) p8123x6_7 p8123x7_9
private theorem p8123x4_9 : Sum (page 8123) 128 133 11385 := join (a:=128) (n:=64) (m:=69) (z:=16400) (w:=(-5015)) p8123x4_6 p8123x6_9
private theorem p8123x0_9 : Sum (page 8123) 0 261 (-622) := join (a:=0) (n:=128) (m:=133) (z:=(-12007)) (w:=11385) p8123x0_4 p8123x4_9
private theorem r8123 : Mixed 8123 8124 := rect_one (certify (K:=460) (blocks:=261) (s:=1083) (t:=(-622)) (by decide +kernel) s8123x0_3 p8123x0_9 (by decide +kernel))
private theorem g8123 : Mixed 8124 8147 := from_sparse (skip_interval (n:=23) (w:=0x81210088080e04018089e080280806041780816400d8081a04) (by decide +kernel))
private theorem s8147x0_1 : Sum (candidate 8147) 1 192 2301 := checked (by decide +kernel)
private theorem s8147x1_2 : Sum (candidate 8147) 193 192 (-7569) := checked (by decide +kernel)
private theorem s8147x2_3 : Sum (candidate 8147) 385 77 6413 := checked (by decide +kernel)
private theorem s8147x1_3 : Sum (candidate 8147) 193 269 (-1156) := join (a:=193) (n:=192) (m:=77) (z:=(-7569)) (w:=6413) s8147x1_2 s8147x2_3
private theorem s8147x0_3 : Sum (candidate 8147) 1 461 1145 := join (a:=1) (n:=192) (m:=269) (z:=2301) (w:=(-1156)) s8147x0_1 s8147x1_3
private theorem p8147x0_1 : Sum (page 8147) 0 32 113036 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8147x1_2 : Sum (page 8147) 32 32 (-91108) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8147x0_2 : Sum (page 8147) 0 64 21928 := join (a:=0) (n:=32) (m:=32) (z:=113036) (w:=(-91108)) p8147x0_1 p8147x1_2
private theorem p8147x2_3 : Sum (page 8147) 64 32 (-116313) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8147x3_4 : Sum (page 8147) 96 32 82565 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8147x2_4 : Sum (page 8147) 64 64 (-33748) := join (a:=64) (n:=32) (m:=32) (z:=(-116313)) (w:=82565) p8147x2_3 p8147x3_4
private theorem p8147x0_4 : Sum (page 8147) 0 128 (-11820) := join (a:=0) (n:=64) (m:=64) (z:=21928) (w:=(-33748)) p8147x0_2 p8147x2_4
private theorem p8147x4_5 : Sum (page 8147) 128 32 12246 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8147x5_6 : Sum (page 8147) 160 32 4014 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8147x4_6 : Sum (page 8147) 128 64 16260 := join (a:=128) (n:=32) (m:=32) (z:=12246) (w:=4014) p8147x4_5 p8147x5_6
private theorem p8147x6_7 : Sum (page 8147) 192 32 (-53751) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8147x7_8 : Sum (page 8147) 224 32 59271 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8147x8_9 : Sum (page 8147) 256 4 (-11104) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8147x7_9 : Sum (page 8147) 224 36 48167 := join (a:=224) (n:=32) (m:=4) (z:=59271) (w:=(-11104)) p8147x7_8 p8147x8_9
private theorem p8147x6_9 : Sum (page 8147) 192 68 (-5584) := join (a:=192) (n:=32) (m:=36) (z:=(-53751)) (w:=48167) p8147x6_7 p8147x7_9
private theorem p8147x4_9 : Sum (page 8147) 128 132 10676 := join (a:=128) (n:=64) (m:=68) (z:=16260) (w:=(-5584)) p8147x4_6 p8147x6_9
private theorem p8147x0_9 : Sum (page 8147) 0 260 (-1144) := join (a:=0) (n:=128) (m:=132) (z:=(-11820)) (w:=10676) p8147x0_4 p8147x4_9
private theorem r8147 : Mixed 8147 8148 := rect_one (certify (K:=461) (blocks:=260) (s:=1145) (t:=(-1144)) (by decide +kernel) s8147x0_3 p8147x0_9 (by decide +kernel))
private theorem g8147 : Mixed 8148 8161 := from_sparse (skip_interval (n:=13) (w:=0x20148080604028083e08018083a04) (by decide +kernel))
private theorem s8161x0_1 : Sum (candidate 8161) 1 192 2437 := checked (by decide +kernel)
private theorem s8161x1_2 : Sum (candidate 8161) 193 192 (-7746) := checked (by decide +kernel)
private theorem s8161x2_3 : Sum (candidate 8161) 385 76 6402 := checked (by decide +kernel)
private theorem s8161x1_3 : Sum (candidate 8161) 193 268 (-1344) := join (a:=193) (n:=192) (m:=76) (z:=(-7746)) (w:=6402) s8161x1_2 s8161x2_3
private theorem s8161x0_3 : Sum (candidate 8161) 1 460 1093 := join (a:=1) (n:=192) (m:=268) (z:=2437) (w:=(-1344)) s8161x0_1 s8161x1_3
private theorem p8161x0_1 : Sum (page 8161) 0 32 112841 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8161x1_2 : Sum (page 8161) 32 32 (-90992) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8161x0_2 : Sum (page 8161) 0 64 21849 := join (a:=0) (n:=32) (m:=32) (z:=112841) (w:=(-90992)) p8161x0_1 p8161x1_2
private theorem p8161x2_3 : Sum (page 8161) 64 32 (-116150) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8161x3_4 : Sum (page 8161) 96 32 82445 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8161x2_4 : Sum (page 8161) 64 64 (-33705) := join (a:=64) (n:=32) (m:=32) (z:=(-116150)) (w:=82445) p8161x2_3 p8161x3_4
private theorem p8161x0_4 : Sum (page 8161) 0 128 (-11856) := join (a:=0) (n:=64) (m:=64) (z:=21849) (w:=(-33705)) p8161x0_2 p8161x2_4
private theorem p8161x4_5 : Sum (page 8161) 128 32 12274 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8161x5_6 : Sum (page 8161) 160 32 3998 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8161x4_6 : Sum (page 8161) 128 64 16272 := join (a:=128) (n:=32) (m:=32) (z:=12274) (w:=3998) p8161x4_5 p8161x5_6
private theorem p8161x6_7 : Sum (page 8161) 192 32 (-53630) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8161x7_8 : Sum (page 8161) 224 32 59203 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8161x8_9 : Sum (page 8161) 256 4 (-11081) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8161x7_9 : Sum (page 8161) 224 36 48122 := join (a:=224) (n:=32) (m:=4) (z:=59203) (w:=(-11081)) p8161x7_8 p8161x8_9
private theorem p8161x6_9 : Sum (page 8161) 192 68 (-5508) := join (a:=192) (n:=32) (m:=36) (z:=(-53630)) (w:=48122) p8161x6_7 p8161x7_9
private theorem p8161x4_9 : Sum (page 8161) 128 132 10764 := join (a:=128) (n:=64) (m:=68) (z:=16272) (w:=(-5508)) p8161x4_6 p8161x6_9
private theorem p8161x0_9 : Sum (page 8161) 0 260 (-1092) := join (a:=0) (n:=128) (m:=132) (z:=(-11856)) (w:=10764) p8161x0_4 p8161x4_9
private theorem r8161 : Mixed 8161 8162 := rect_one (certify (K:=460) (blocks:=260) (s:=1093) (t:=(-1092)) (by decide +kernel) s8161x0_3 p8161x0_9 (by decide +kernel))
private theorem g8161 : Mixed 8162 8167 := from_sparse (skip_interval (n:=5) (w:=0x2028101202) (by decide +kernel))
private theorem s8167x0_1 : Sum (candidate 8167) 1 192 2063 := checked (by decide +kernel)
private theorem s8167x1_2 : Sum (candidate 8167) 193 192 (-7244) := checked (by decide +kernel)
private theorem s8167x2_3 : Sum (candidate 8167) 385 75 6360 := checked (by decide +kernel)
private theorem s8167x1_3 : Sum (candidate 8167) 193 267 (-884) := join (a:=193) (n:=192) (m:=75) (z:=(-7244)) (w:=6360) s8167x1_2 s8167x2_3
private theorem s8167x0_3 : Sum (candidate 8167) 1 459 1179 := join (a:=1) (n:=192) (m:=267) (z:=2063) (w:=(-884)) s8167x0_1 s8167x1_3
private theorem p8167x0_1 : Sum (page 8167) 0 32 112804 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8167x1_2 : Sum (page 8167) 32 32 (-90854) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8167x0_2 : Sum (page 8167) 0 64 21950 := join (a:=0) (n:=32) (m:=32) (z:=112804) (w:=(-90854)) p8167x0_1 p8167x1_2
private theorem p8167x2_3 : Sum (page 8167) 64 32 (-116102) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8167x3_4 : Sum (page 8167) 96 32 82327 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8167x2_4 : Sum (page 8167) 64 64 (-33775) := join (a:=64) (n:=32) (m:=32) (z:=(-116102)) (w:=82327) p8167x2_3 p8167x3_4
private theorem p8167x0_4 : Sum (page 8167) 0 128 (-11825) := join (a:=0) (n:=64) (m:=64) (z:=21950) (w:=(-33775)) p8167x0_2 p8167x2_4
private theorem p8167x4_5 : Sum (page 8167) 128 32 12241 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8167x5_6 : Sum (page 8167) 160 32 3990 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8167x4_6 : Sum (page 8167) 128 64 16231 := join (a:=128) (n:=32) (m:=32) (z:=12241) (w:=3990) p8167x4_5 p8167x5_6
private theorem p8167x6_7 : Sum (page 8167) 192 32 (-53640) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8167x7_8 : Sum (page 8167) 224 32 59161 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8167x8_9 : Sum (page 8167) 256 4 (-11105) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8167x7_9 : Sum (page 8167) 224 36 48056 := join (a:=224) (n:=32) (m:=4) (z:=59161) (w:=(-11105)) p8167x7_8 p8167x8_9
private theorem p8167x6_9 : Sum (page 8167) 192 68 (-5584) := join (a:=192) (n:=32) (m:=36) (z:=(-53640)) (w:=48056) p8167x6_7 p8167x7_9
private theorem p8167x4_9 : Sum (page 8167) 128 132 10647 := join (a:=128) (n:=64) (m:=68) (z:=16231) (w:=(-5584)) p8167x4_6 p8167x6_9
private theorem p8167x0_9 : Sum (page 8167) 0 260 (-1178) := join (a:=0) (n:=128) (m:=132) (z:=(-11825)) (w:=10647) p8167x0_4 p8167x4_9
private theorem r8167 : Mixed 8167 8168 := rect_one (certify (K:=459) (blocks:=260) (s:=1179) (t:=(-1178)) (by decide +kernel) s8167x0_3 p8167x0_9 (by decide +kernel))
private theorem g8167 : Mixed 8168 8171 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s8171x0_1 : Sum (candidate 8171) 1 192 2118 := checked (by decide +kernel)
private theorem s8171x1_2 : Sum (candidate 8171) 193 192 (-7368) := checked (by decide +kernel)
private theorem s8171x2_3 : Sum (candidate 8171) 385 75 6407 := checked (by decide +kernel)
private theorem s8171x1_3 : Sum (candidate 8171) 193 267 (-961) := join (a:=193) (n:=192) (m:=75) (z:=(-7368)) (w:=6407) s8171x1_2 s8171x2_3
private theorem s8171x0_3 : Sum (candidate 8171) 1 459 1157 := join (a:=1) (n:=192) (m:=267) (z:=2118) (w:=(-961)) s8171x0_1 s8171x1_3
private theorem p8171x0_1 : Sum (page 8171) 0 32 112657 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8171x1_2 : Sum (page 8171) 32 32 (-90838) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8171x0_2 : Sum (page 8171) 0 64 21819 := join (a:=0) (n:=32) (m:=32) (z:=112657) (w:=(-90838)) p8171x0_1 p8171x1_2
private theorem p8171x2_3 : Sum (page 8171) 64 32 (-116024) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8171x3_4 : Sum (page 8171) 96 32 82303 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8171x2_4 : Sum (page 8171) 64 64 (-33721) := join (a:=64) (n:=32) (m:=32) (z:=(-116024)) (w:=82303) p8171x2_3 p8171x3_4
private theorem p8171x0_4 : Sum (page 8171) 0 128 (-11902) := join (a:=0) (n:=64) (m:=64) (z:=21819) (w:=(-33721)) p8171x0_2 p8171x2_4
private theorem p8171x4_5 : Sum (page 8171) 128 32 12232 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8171x5_6 : Sum (page 8171) 160 32 4000 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8171x4_6 : Sum (page 8171) 128 64 16232 := join (a:=128) (n:=32) (m:=32) (z:=12232) (w:=4000) p8171x4_5 p8171x5_6
private theorem p8171x6_7 : Sum (page 8171) 192 32 (-53592) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8171x7_8 : Sum (page 8171) 224 32 59175 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8171x8_9 : Sum (page 8171) 256 4 (-11069) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8171x7_9 : Sum (page 8171) 224 36 48106 := join (a:=224) (n:=32) (m:=4) (z:=59175) (w:=(-11069)) p8171x7_8 p8171x8_9
private theorem p8171x6_9 : Sum (page 8171) 192 68 (-5486) := join (a:=192) (n:=32) (m:=36) (z:=(-53592)) (w:=48106) p8171x6_7 p8171x7_9
private theorem p8171x4_9 : Sum (page 8171) 128 132 10746 := join (a:=128) (n:=64) (m:=68) (z:=16232) (w:=(-5486)) p8171x4_6 p8171x6_9
private theorem p8171x0_9 : Sum (page 8171) 0 260 (-1156) := join (a:=0) (n:=128) (m:=132) (z:=(-11902)) (w:=10746) p8171x0_4 p8171x4_9
private theorem r8171 : Mixed 8171 8172 := rect_one (certify (K:=459) (blocks:=260) (s:=1157) (t:=(-1156)) (by decide +kernel) s8171x0_3 p8171x0_9 (by decide +kernel))
private theorem g8171 : Mixed 8172 8179 := from_sparse (skip_interval (n:=7) (w:=0x81a10018081604) (by decide +kernel))
private theorem s8179x0_1 : Sum (candidate 8179) 1 192 2065 := checked (by decide +kernel)
private theorem s8179x1_2 : Sum (candidate 8179) 193 192 (-7285) := checked (by decide +kernel)
private theorem s8179x2_3 : Sum (candidate 8179) 385 75 6375 := checked (by decide +kernel)
private theorem s8179x1_3 : Sum (candidate 8179) 193 267 (-910) := join (a:=193) (n:=192) (m:=75) (z:=(-7285)) (w:=6375) s8179x1_2 s8179x2_3
private theorem s8179x0_3 : Sum (candidate 8179) 1 459 1155 := join (a:=1) (n:=192) (m:=267) (z:=2065) (w:=(-910)) s8179x0_1 s8179x1_3
private theorem p8179x0_1 : Sum (page 8179) 0 32 112625 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8179x1_2 : Sum (page 8179) 32 32 (-90777) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8179x0_2 : Sum (page 8179) 0 64 21848 := join (a:=0) (n:=32) (m:=32) (z:=112625) (w:=(-90777)) p8179x0_1 p8179x1_2
private theorem p8179x2_3 : Sum (page 8179) 64 32 (-115904) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8179x3_4 : Sum (page 8179) 96 32 82236 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8179x2_4 : Sum (page 8179) 64 64 (-33668) := join (a:=64) (n:=32) (m:=32) (z:=(-115904)) (w:=82236) p8179x2_3 p8179x3_4
private theorem p8179x0_4 : Sum (page 8179) 0 128 (-11820) := join (a:=0) (n:=64) (m:=64) (z:=21848) (w:=(-33668)) p8179x0_2 p8179x2_4
private theorem p8179x4_5 : Sum (page 8179) 128 32 12204 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8179x5_6 : Sum (page 8179) 160 32 3980 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8179x4_6 : Sum (page 8179) 128 64 16184 := join (a:=128) (n:=32) (m:=32) (z:=12204) (w:=3980) p8179x4_5 p8179x5_6
private theorem p8179x6_7 : Sum (page 8179) 192 32 (-53533) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8179x7_8 : Sum (page 8179) 224 32 59078 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8179x8_9 : Sum (page 8179) 256 4 (-11063) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8179x7_9 : Sum (page 8179) 224 36 48015 := join (a:=224) (n:=32) (m:=4) (z:=59078) (w:=(-11063)) p8179x7_8 p8179x8_9
private theorem p8179x6_9 : Sum (page 8179) 192 68 (-5518) := join (a:=192) (n:=32) (m:=36) (z:=(-53533)) (w:=48015) p8179x6_7 p8179x7_9
private theorem p8179x4_9 : Sum (page 8179) 128 132 10666 := join (a:=128) (n:=64) (m:=68) (z:=16184) (w:=(-5518)) p8179x4_6 p8179x6_9
private theorem p8179x0_9 : Sum (page 8179) 0 260 (-1154) := join (a:=0) (n:=128) (m:=132) (z:=(-11820)) (w:=10666) p8179x0_4 p8179x4_9
private theorem r8179 : Mixed 8179 8180 := rect_one (certify (K:=459) (blocks:=260) (s:=1155) (t:=(-1154)) (by decide +kernel) s8179x0_3 p8179x0_9 (by decide +kernel))
private theorem g8179 : Mixed 8180 8191 := from_sparse (skip_interval (n:=11) (w:=0x82604018080a0818808a204) (by decide +kernel))
private theorem s8191x0_1 : Sum (candidate 8191) 1 192 2417 := checked (by decide +kernel)
private theorem s8191x1_2 : Sum (candidate 8191) 193 192 (-7445) := checked (by decide +kernel)
private theorem s8191x2_3 : Sum (candidate 8191) 385 76 6269 := checked (by decide +kernel)
private theorem s8191x1_3 : Sum (candidate 8191) 193 268 (-1176) := join (a:=193) (n:=192) (m:=76) (z:=(-7445)) (w:=6269) s8191x1_2 s8191x2_3
private theorem s8191x0_3 : Sum (candidate 8191) 1 460 1241 := join (a:=1) (n:=192) (m:=268) (z:=2417) (w:=(-1176)) s8191x0_1 s8191x1_3
private theorem p8191x0_1 : Sum (page 8191) 0 32 112426 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8191x1_2 : Sum (page 8191) 32 32 (-90610) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8191x0_2 : Sum (page 8191) 0 64 21816 := join (a:=0) (n:=32) (m:=32) (z:=112426) (w:=(-90610)) p8191x0_1 p8191x1_2
private theorem p8191x2_3 : Sum (page 8191) 64 32 (-115707) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8191x3_4 : Sum (page 8191) 96 32 82064 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8191x2_4 : Sum (page 8191) 64 64 (-33643) := join (a:=64) (n:=32) (m:=32) (z:=(-115707)) (w:=82064) p8191x2_3 p8191x3_4
private theorem p8191x0_4 : Sum (page 8191) 0 128 (-11827) := join (a:=0) (n:=64) (m:=64) (z:=21816) (w:=(-33643)) p8191x0_2 p8191x2_4
private theorem p8191x4_5 : Sum (page 8191) 128 32 12123 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8191x5_6 : Sum (page 8191) 160 32 3991 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8191x4_6 : Sum (page 8191) 128 64 16114 := join (a:=128) (n:=32) (m:=32) (z:=12123) (w:=3991) p8191x4_5 p8191x5_6
private theorem p8191x6_7 : Sum (page 8191) 192 32 (-53488) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8191x7_8 : Sum (page 8191) 224 32 59020 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8191x8_9 : Sum (page 8191) 256 3 (-9679) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8191x7_9 : Sum (page 8191) 224 35 49341 := join (a:=224) (n:=32) (m:=3) (z:=59020) (w:=(-9679)) p8191x7_8 p8191x8_9
private theorem p8191x6_9 : Sum (page 8191) 192 67 (-4147) := join (a:=192) (n:=32) (m:=35) (z:=(-53488)) (w:=49341) p8191x6_7 p8191x7_9
private theorem p8191x4_9 : Sum (page 8191) 128 131 11967 := join (a:=128) (n:=64) (m:=67) (z:=16114) (w:=(-4147)) p8191x4_6 p8191x6_9
private theorem p8191x0_9 : Sum (page 8191) 0 259 140 := join (a:=0) (n:=128) (m:=131) (z:=(-11827)) (w:=11967) p8191x0_4 p8191x4_9
private theorem r8191 : Mixed 8191 8192 := rect_one (certify (K:=460) (blocks:=259) (s:=1241) (t:=140) (by decide +kernel) s8191x0_3 p8191x0_9 (by decide +kernel))
private theorem s8192x0_1 : Sum (candidate 8192) 1 192 2415 := checked (by decide +kernel)
private theorem s8192x1_2 : Sum (candidate 8192) 193 192 (-7532) := checked (by decide +kernel)
private theorem s8192x2_3 : Sum (candidate 8192) 385 76 6240 := checked (by decide +kernel)
private theorem s8192x1_3 : Sum (candidate 8192) 193 268 (-1292) := join (a:=193) (n:=192) (m:=76) (z:=(-7532)) (w:=6240) s8192x1_2 s8192x2_3
private theorem s8192x0_3 : Sum (candidate 8192) 1 460 1123 := join (a:=1) (n:=192) (m:=268) (z:=2415) (w:=(-1292)) s8192x0_1 s8192x1_3
private theorem p8192x0_1 : Sum (page 8192) 0 32 112415 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8192x1_2 : Sum (page 8192) 32 32 (-90591) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8192x0_2 : Sum (page 8192) 0 64 21824 := join (a:=0) (n:=32) (m:=32) (z:=112415) (w:=(-90591)) p8192x0_1 p8192x1_2
private theorem p8192x2_3 : Sum (page 8192) 64 32 (-115745) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8192x3_4 : Sum (page 8192) 96 32 82053 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8192x2_4 : Sum (page 8192) 64 64 (-33692) := join (a:=64) (n:=32) (m:=32) (z:=(-115745)) (w:=82053) p8192x2_3 p8192x3_4
private theorem p8192x0_4 : Sum (page 8192) 0 128 (-11868) := join (a:=0) (n:=64) (m:=64) (z:=21824) (w:=(-33692)) p8192x0_2 p8192x2_4
private theorem p8192x4_5 : Sum (page 8192) 128 32 12211 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8192x5_6 : Sum (page 8192) 160 32 3998 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8192x4_6 : Sum (page 8192) 128 64 16209 := join (a:=128) (n:=32) (m:=32) (z:=12211) (w:=3998) p8192x4_5 p8192x5_6
private theorem p8192x6_7 : Sum (page 8192) 192 32 (-53409) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8192x7_8 : Sum (page 8192) 224 32 59001 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8192x8_9 : Sum (page 8192) 256 3 (-9675) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8192x7_9 : Sum (page 8192) 224 35 49326 := join (a:=224) (n:=32) (m:=3) (z:=59001) (w:=(-9675)) p8192x7_8 p8192x8_9
private theorem p8192x6_9 : Sum (page 8192) 192 67 (-4083) := join (a:=192) (n:=32) (m:=35) (z:=(-53409)) (w:=49326) p8192x6_7 p8192x7_9
private theorem p8192x4_9 : Sum (page 8192) 128 131 12126 := join (a:=128) (n:=64) (m:=67) (z:=16209) (w:=(-4083)) p8192x4_6 p8192x6_9
private theorem p8192x0_9 : Sum (page 8192) 0 259 258 := join (a:=0) (n:=128) (m:=131) (z:=(-11868)) (w:=12126) p8192x0_4 p8192x4_9
private theorem r8192 : Mixed 8192 8193 := rect_one (certify (K:=460) (blocks:=259) (s:=1123) (t:=258) (by decide +kernel) s8192x0_3 p8192x0_9 (by decide +kernel))
private theorem g8192 : Mixed 8193 8209 := from_sparse (skip_interval (n:=16) (w:=0x8074040302034043b040240407020140403) (by decide +kernel))
private theorem s8209x0_1 : Sum (candidate 8209) 1 192 2105 := checked (by decide +kernel)
private theorem s8209x1_2 : Sum (candidate 8209) 193 192 (-6948) := checked (by decide +kernel)
private theorem s8209x2_3 : Sum (candidate 8209) 385 75 6083 := checked (by decide +kernel)
private theorem s8209x1_3 : Sum (candidate 8209) 193 267 (-865) := join (a:=193) (n:=192) (m:=75) (z:=(-6948)) (w:=6083) s8209x1_2 s8209x2_3
private theorem s8209x0_3 : Sum (candidate 8209) 1 459 1240 := join (a:=1) (n:=192) (m:=267) (z:=2105) (w:=(-865)) s8209x0_1 s8209x1_3
private theorem p8209x0_1 : Sum (page 8209) 0 32 112240 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8209x1_2 : Sum (page 8209) 32 32 (-90419) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8209x0_2 : Sum (page 8209) 0 64 21821 := join (a:=0) (n:=32) (m:=32) (z:=112240) (w:=(-90419)) p8209x0_1 p8209x1_2
private theorem p8209x2_3 : Sum (page 8209) 64 32 (-115507) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8209x3_4 : Sum (page 8209) 96 32 81914 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8209x2_4 : Sum (page 8209) 64 64 (-33593) := join (a:=64) (n:=32) (m:=32) (z:=(-115507)) (w:=81914) p8209x2_3 p8209x3_4
private theorem p8209x0_4 : Sum (page 8209) 0 128 (-11772) := join (a:=0) (n:=64) (m:=64) (z:=21821) (w:=(-33593)) p8209x0_2 p8209x2_4
private theorem p8209x4_5 : Sum (page 8209) 128 32 12159 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8209x5_6 : Sum (page 8209) 160 32 3890 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8209x4_6 : Sum (page 8209) 128 64 16049 := join (a:=128) (n:=32) (m:=32) (z:=12159) (w:=3890) p8209x4_5 p8209x5_6
private theorem p8209x6_7 : Sum (page 8209) 192 32 (-53362) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8209x7_8 : Sum (page 8209) 224 32 58878 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8209x8_9 : Sum (page 8209) 256 3 (-9655) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8209x7_9 : Sum (page 8209) 224 35 49223 := join (a:=224) (n:=32) (m:=3) (z:=58878) (w:=(-9655)) p8209x7_8 p8209x8_9
private theorem p8209x6_9 : Sum (page 8209) 192 67 (-4139) := join (a:=192) (n:=32) (m:=35) (z:=(-53362)) (w:=49223) p8209x6_7 p8209x7_9
private theorem p8209x4_9 : Sum (page 8209) 128 131 11910 := join (a:=128) (n:=64) (m:=67) (z:=16049) (w:=(-4139)) p8209x4_6 p8209x6_9
private theorem p8209x0_9 : Sum (page 8209) 0 259 138 := join (a:=0) (n:=128) (m:=131) (z:=(-11772)) (w:=11910) p8209x0_4 p8209x4_9
private theorem r8209 : Mixed 8209 8210 := rect_one (certify (K:=459) (blocks:=259) (s:=1240) (t:=138) (by decide +kernel) s8209x0_3 p8209x0_9 (by decide +kernel))
private theorem g8209 : Mixed 8210 8219 := from_sparse (skip_interval (n:=9) (w:=0x2048200a02158100602) (by decide +kernel))
private theorem s8219x0_1 : Sum (candidate 8219) 1 192 2394 := checked (by decide +kernel)
private theorem s8219x1_2 : Sum (candidate 8219) 193 192 (-7272) := checked (by decide +kernel)
private theorem s8219x2_3 : Sum (candidate 8219) 385 74 6095 := checked (by decide +kernel)
private theorem s8219x1_3 : Sum (candidate 8219) 193 266 (-1177) := join (a:=193) (n:=192) (m:=74) (z:=(-7272)) (w:=6095) s8219x1_2 s8219x2_3
private theorem s8219x0_3 : Sum (candidate 8219) 1 458 1217 := join (a:=1) (n:=192) (m:=266) (z:=2394) (w:=(-1177)) s8219x0_1 s8219x1_3
private theorem p8219x0_1 : Sum (page 8219) 0 32 112071 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8219x1_2 : Sum (page 8219) 32 32 (-90287) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8219x0_2 : Sum (page 8219) 0 64 21784 := join (a:=0) (n:=32) (m:=32) (z:=112071) (w:=(-90287)) p8219x0_1 p8219x1_2
private theorem p8219x2_3 : Sum (page 8219) 64 32 (-115354) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8219x3_4 : Sum (page 8219) 96 32 81754 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8219x2_4 : Sum (page 8219) 64 64 (-33600) := join (a:=64) (n:=32) (m:=32) (z:=(-115354)) (w:=81754) p8219x2_3 p8219x3_4
private theorem p8219x0_4 : Sum (page 8219) 0 128 (-11816) := join (a:=0) (n:=64) (m:=64) (z:=21784) (w:=(-33600)) p8219x0_2 p8219x2_4
private theorem p8219x4_5 : Sum (page 8219) 128 32 12171 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8219x5_6 : Sum (page 8219) 160 32 3933 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8219x4_6 : Sum (page 8219) 128 64 16104 := join (a:=128) (n:=32) (m:=32) (z:=12171) (w:=3933) p8219x4_5 p8219x5_6
private theorem p8219x6_7 : Sum (page 8219) 192 32 (-53285) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8219x7_8 : Sum (page 8219) 224 32 58800 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8219x8_9 : Sum (page 8219) 256 3 (-9645) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8219x7_9 : Sum (page 8219) 224 35 49155 := join (a:=224) (n:=32) (m:=3) (z:=58800) (w:=(-9645)) p8219x7_8 p8219x8_9
private theorem p8219x6_9 : Sum (page 8219) 192 67 (-4130) := join (a:=192) (n:=32) (m:=35) (z:=(-53285)) (w:=49155) p8219x6_7 p8219x7_9
private theorem p8219x4_9 : Sum (page 8219) 128 131 11974 := join (a:=128) (n:=64) (m:=67) (z:=16104) (w:=(-4130)) p8219x4_6 p8219x6_9
private theorem p8219x0_9 : Sum (page 8219) 0 259 158 := join (a:=0) (n:=128) (m:=131) (z:=(-11816)) (w:=11974) p8219x0_4 p8219x4_9
private theorem r8219 : Mixed 8219 8220 := rect_one (certify (K:=458) (blocks:=259) (s:=1217) (t:=158) (by decide +kernel) s8219x0_3 p8219x0_9 (by decide +kernel))
private theorem g8219 : Mixed 8220 8221 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s8221x0_1 : Sum (candidate 8221) 1 192 2247 := checked (by decide +kernel)
private theorem s8221x1_2 : Sum (candidate 8221) 193 192 (-6978) := checked (by decide +kernel)
private theorem s8221x2_3 : Sum (candidate 8221) 385 74 6078 := checked (by decide +kernel)
private theorem s8221x1_3 : Sum (candidate 8221) 193 266 (-900) := join (a:=193) (n:=192) (m:=74) (z:=(-6978)) (w:=6078) s8221x1_2 s8221x2_3
private theorem s8221x0_3 : Sum (candidate 8221) 1 458 1347 := join (a:=1) (n:=192) (m:=266) (z:=2247) (w:=(-900)) s8221x0_1 s8221x1_3
private theorem p8221x0_1 : Sum (page 8221) 0 32 112085 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8221x1_2 : Sum (page 8221) 32 32 (-90319) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8221x0_2 : Sum (page 8221) 0 64 21766 := join (a:=0) (n:=32) (m:=32) (z:=112085) (w:=(-90319)) p8221x0_1 p8221x1_2
private theorem p8221x2_3 : Sum (page 8221) 64 32 (-115447) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8221x3_4 : Sum (page 8221) 96 32 81787 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8221x2_4 : Sum (page 8221) 64 64 (-33660) := join (a:=64) (n:=32) (m:=32) (z:=(-115447)) (w:=81787) p8221x2_3 p8221x3_4
private theorem p8221x0_4 : Sum (page 8221) 0 128 (-11894) := join (a:=0) (n:=64) (m:=64) (z:=21766) (w:=(-33660)) p8221x0_2 p8221x2_4
private theorem p8221x4_5 : Sum (page 8221) 128 32 12181 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8221x5_6 : Sum (page 8221) 160 32 3908 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8221x4_6 : Sum (page 8221) 128 64 16089 := join (a:=128) (n:=32) (m:=32) (z:=12181) (w:=3908) p8221x4_5 p8221x5_6
private theorem p8221x6_7 : Sum (page 8221) 192 32 (-53289) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8221x7_8 : Sum (page 8221) 224 32 58781 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8221x8_9 : Sum (page 8221) 256 3 (-9659) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8221x7_9 : Sum (page 8221) 224 35 49122 := join (a:=224) (n:=32) (m:=3) (z:=58781) (w:=(-9659)) p8221x7_8 p8221x8_9
private theorem p8221x6_9 : Sum (page 8221) 192 67 (-4167) := join (a:=192) (n:=32) (m:=35) (z:=(-53289)) (w:=49122) p8221x6_7 p8221x7_9
private theorem p8221x4_9 : Sum (page 8221) 128 131 11922 := join (a:=128) (n:=64) (m:=67) (z:=16089) (w:=(-4167)) p8221x4_6 p8221x6_9
private theorem p8221x0_9 : Sum (page 8221) 0 259 28 := join (a:=0) (n:=128) (m:=131) (z:=(-11894)) (w:=11922) p8221x0_4 p8221x4_9
private theorem r8221 : Mixed 8221 8222 := rect_one (certify (K:=458) (blocks:=259) (s:=1347) (t:=28) (by decide +kernel) s8221x0_3 p8221x0_9 (by decide +kernel))
private theorem g8221 : Mixed 8222 8231 := from_sparse (skip_interval (n:=9) (w:=0x20181026020c8800602) (by decide +kernel))
private theorem s8231x0_1 : Sum (candidate 8231) 1 192 2211 := checked (by decide +kernel)
private theorem s8231x1_2 : Sum (candidate 8231) 193 192 (-7107) := checked (by decide +kernel)
private theorem s8231x2_3 : Sum (candidate 8231) 385 74 5961 := checked (by decide +kernel)
private theorem s8231x1_3 : Sum (candidate 8231) 193 266 (-1146) := join (a:=193) (n:=192) (m:=74) (z:=(-7107)) (w:=5961) s8231x1_2 s8231x2_3
private theorem s8231x0_3 : Sum (candidate 8231) 1 458 1065 := join (a:=1) (n:=192) (m:=266) (z:=2211) (w:=(-1146)) s8231x0_1 s8231x1_3
private theorem p8231x0_1 : Sum (page 8231) 0 32 111872 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8231x1_2 : Sum (page 8231) 32 32 (-90119) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8231x0_2 : Sum (page 8231) 0 64 21753 := join (a:=0) (n:=32) (m:=32) (z:=111872) (w:=(-90119)) p8231x0_1 p8231x1_2
private theorem p8231x2_3 : Sum (page 8231) 64 32 (-115244) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8231x3_4 : Sum (page 8231) 96 32 81738 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8231x2_4 : Sum (page 8231) 64 64 (-33506) := join (a:=64) (n:=32) (m:=32) (z:=(-115244)) (w:=81738) p8231x2_3 p8231x3_4
private theorem p8231x0_4 : Sum (page 8231) 0 128 (-11753) := join (a:=0) (n:=64) (m:=64) (z:=21753) (w:=(-33506)) p8231x0_2 p8231x2_4
private theorem p8231x4_5 : Sum (page 8231) 128 32 12201 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8231x5_6 : Sum (page 8231) 160 32 3900 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8231x4_6 : Sum (page 8231) 128 64 16101 := join (a:=128) (n:=32) (m:=32) (z:=12201) (w:=3900) p8231x4_5 p8231x5_6
private theorem p8231x6_7 : Sum (page 8231) 192 32 (-53173) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8231x7_8 : Sum (page 8231) 224 32 58748 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8231x8_9 : Sum (page 8231) 256 3 (-9613) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8231x7_9 : Sum (page 8231) 224 35 49135 := join (a:=224) (n:=32) (m:=3) (z:=58748) (w:=(-9613)) p8231x7_8 p8231x8_9
private theorem p8231x6_9 : Sum (page 8231) 192 67 (-4038) := join (a:=192) (n:=32) (m:=35) (z:=(-53173)) (w:=49135) p8231x6_7 p8231x7_9
private theorem p8231x4_9 : Sum (page 8231) 128 131 12063 := join (a:=128) (n:=64) (m:=67) (z:=16101) (w:=(-4038)) p8231x4_6 p8231x6_9
private theorem p8231x0_9 : Sum (page 8231) 0 259 310 := join (a:=0) (n:=128) (m:=131) (z:=(-11753)) (w:=12063) p8231x0_4 p8231x4_9
private theorem r8231 : Mixed 8231 8232 := rect_one (certify (K:=458) (blocks:=259) (s:=1065) (t:=310) (by decide +kernel) s8231x0_3 p8231x0_9 (by decide +kernel))
private theorem g8231 : Mixed 8232 8233 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s8233x0_1 : Sum (candidate 8233) 1 192 2270 := checked (by decide +kernel)
private theorem s8233x1_2 : Sum (candidate 8233) 193 192 (-7088) := checked (by decide +kernel)
private theorem s8233x2_3 : Sum (candidate 8233) 385 73 6021 := checked (by decide +kernel)
private theorem s8233x1_3 : Sum (candidate 8233) 193 265 (-1067) := join (a:=193) (n:=192) (m:=73) (z:=(-7088)) (w:=6021) s8233x1_2 s8233x2_3
private theorem s8233x0_3 : Sum (candidate 8233) 1 457 1203 := join (a:=1) (n:=192) (m:=265) (z:=2270) (w:=(-1067)) s8233x0_1 s8233x1_3
private theorem p8233x0_1 : Sum (page 8233) 0 32 111878 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8233x1_2 : Sum (page 8233) 32 32 (-90130) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8233x0_2 : Sum (page 8233) 0 64 21748 := join (a:=0) (n:=32) (m:=32) (z:=111878) (w:=(-90130)) p8233x0_1 p8233x1_2
private theorem p8233x2_3 : Sum (page 8233) 64 32 (-115184) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8233x3_4 : Sum (page 8233) 96 32 81686 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8233x2_4 : Sum (page 8233) 64 64 (-33498) := join (a:=64) (n:=32) (m:=32) (z:=(-115184)) (w:=81686) p8233x2_3 p8233x3_4
private theorem p8233x0_4 : Sum (page 8233) 0 128 (-11750) := join (a:=0) (n:=64) (m:=64) (z:=21748) (w:=(-33498)) p8233x0_2 p8233x2_4
private theorem p8233x4_5 : Sum (page 8233) 128 32 12096 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8233x5_6 : Sum (page 8233) 160 32 3952 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8233x4_6 : Sum (page 8233) 128 64 16048 := join (a:=128) (n:=32) (m:=32) (z:=12096) (w:=3952) p8233x4_5 p8233x5_6
private theorem p8233x6_7 : Sum (page 8233) 192 32 (-53190) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8233x7_8 : Sum (page 8233) 224 32 58692 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8233x8_9 : Sum (page 8233) 256 3 (-9631) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8233x7_9 : Sum (page 8233) 224 35 49061 := join (a:=224) (n:=32) (m:=3) (z:=58692) (w:=(-9631)) p8233x7_8 p8233x8_9
private theorem p8233x6_9 : Sum (page 8233) 192 67 (-4129) := join (a:=192) (n:=32) (m:=35) (z:=(-53190)) (w:=49061) p8233x6_7 p8233x7_9
private theorem p8233x4_9 : Sum (page 8233) 128 131 11919 := join (a:=128) (n:=64) (m:=67) (z:=16048) (w:=(-4129)) p8233x4_6 p8233x6_9
private theorem p8233x0_9 : Sum (page 8233) 0 259 169 := join (a:=0) (n:=128) (m:=131) (z:=(-11750)) (w:=11919) p8233x0_4 p8233x4_9
private theorem r8233 : Mixed 8233 8234 := rect_one (certify (K:=457) (blocks:=259) (s:=1203) (t:=169) (by decide +kernel) s8233x0_3 p8233x0_9 (by decide +kernel))
private theorem g8233 : Mixed 8234 8237 := from_sparse (skip_interval (n:=3) (w:=0x103602) (by decide +kernel))
private theorem s8237x0_1 : Sum (candidate 8237) 1 192 2492 := checked (by decide +kernel)
private theorem s8237x1_2 : Sum (candidate 8237) 193 192 (-7142) := checked (by decide +kernel)
private theorem s8237x2_3 : Sum (candidate 8237) 385 73 5989 := checked (by decide +kernel)
private theorem s8237x1_3 : Sum (candidate 8237) 193 265 (-1153) := join (a:=193) (n:=192) (m:=73) (z:=(-7142)) (w:=5989) s8237x1_2 s8237x2_3
private theorem s8237x0_3 : Sum (candidate 8237) 1 457 1339 := join (a:=1) (n:=192) (m:=265) (z:=2492) (w:=(-1153)) s8237x0_1 s8237x1_3
private theorem p8237x0_1 : Sum (page 8237) 0 32 111782 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8237x1_2 : Sum (page 8237) 32 32 (-90071) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8237x0_2 : Sum (page 8237) 0 64 21711 := join (a:=0) (n:=32) (m:=32) (z:=111782) (w:=(-90071)) p8237x0_1 p8237x1_2
private theorem p8237x2_3 : Sum (page 8237) 64 32 (-115124) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8237x3_4 : Sum (page 8237) 96 32 81632 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8237x2_4 : Sum (page 8237) 64 64 (-33492) := join (a:=64) (n:=32) (m:=32) (z:=(-115124)) (w:=81632) p8237x2_3 p8237x3_4
private theorem p8237x0_4 : Sum (page 8237) 0 128 (-11781) := join (a:=0) (n:=64) (m:=64) (z:=21711) (w:=(-33492)) p8237x0_2 p8237x2_4
private theorem p8237x4_5 : Sum (page 8237) 128 32 12037 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8237x5_6 : Sum (page 8237) 160 32 3921 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8237x4_6 : Sum (page 8237) 128 64 15958 := join (a:=128) (n:=32) (m:=32) (z:=12037) (w:=3921) p8237x4_5 p8237x5_6
private theorem p8237x6_7 : Sum (page 8237) 192 32 (-53211) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8237x7_8 : Sum (page 8237) 224 32 58685 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8237x8_9 : Sum (page 8237) 256 3 (-9618) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8237x7_9 : Sum (page 8237) 224 35 49067 := join (a:=224) (n:=32) (m:=3) (z:=58685) (w:=(-9618)) p8237x7_8 p8237x8_9
private theorem p8237x6_9 : Sum (page 8237) 192 67 (-4144) := join (a:=192) (n:=32) (m:=35) (z:=(-53211)) (w:=49067) p8237x6_7 p8237x7_9
private theorem p8237x4_9 : Sum (page 8237) 128 131 11814 := join (a:=128) (n:=64) (m:=67) (z:=15958) (w:=(-4144)) p8237x4_6 p8237x6_9
private theorem p8237x0_9 : Sum (page 8237) 0 259 33 := join (a:=0) (n:=128) (m:=131) (z:=(-11781)) (w:=11814) p8237x0_4 p8237x4_9
private theorem r8237 : Mixed 8237 8238 := rect_one (certify (K:=457) (blocks:=259) (s:=1339) (t:=33) (by decide +kernel) s8237x0_3 p8237x0_9 (by decide +kernel))
private theorem g8237 : Mixed 8238 8243 := from_sparse (skip_interval (n:=5) (w:=0x2018400e02) (by decide +kernel))
private theorem s8243x0_1 : Sum (candidate 8243) 1 192 2270 := checked (by decide +kernel)
private theorem s8243x1_2 : Sum (candidate 8243) 193 192 (-6899) := checked (by decide +kernel)
private theorem s8243x2_3 : Sum (candidate 8243) 385 73 5982 := checked (by decide +kernel)
private theorem s8243x1_3 : Sum (candidate 8243) 193 265 (-917) := join (a:=193) (n:=192) (m:=73) (z:=(-6899)) (w:=5982) s8243x1_2 s8243x2_3
private theorem s8243x0_3 : Sum (candidate 8243) 1 457 1353 := join (a:=1) (n:=192) (m:=265) (z:=2270) (w:=(-917)) s8243x0_1 s8243x1_3
private theorem p8243x0_1 : Sum (page 8243) 0 32 111758 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8243x1_2 : Sum (page 8243) 32 32 (-90123) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8243x0_2 : Sum (page 8243) 0 64 21635 := join (a:=0) (n:=32) (m:=32) (z:=111758) (w:=(-90123)) p8243x0_1 p8243x1_2
private theorem p8243x2_3 : Sum (page 8243) 64 32 (-115077) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8243x3_4 : Sum (page 8243) 96 32 81568 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8243x2_4 : Sum (page 8243) 64 64 (-33509) := join (a:=64) (n:=32) (m:=32) (z:=(-115077)) (w:=81568) p8243x2_3 p8243x3_4
private theorem p8243x0_4 : Sum (page 8243) 0 128 (-11874) := join (a:=0) (n:=64) (m:=64) (z:=21635) (w:=(-33509)) p8243x0_2 p8243x2_4
private theorem p8243x4_5 : Sum (page 8243) 128 32 12096 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8243x5_6 : Sum (page 8243) 160 32 3860 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8243x4_6 : Sum (page 8243) 128 64 15956 := join (a:=128) (n:=32) (m:=32) (z:=12096) (w:=3860) p8243x4_5 p8243x5_6
private theorem p8243x6_7 : Sum (page 8243) 192 32 (-53070) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8243x7_8 : Sum (page 8243) 224 32 58626 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8243x8_9 : Sum (page 8243) 256 3 (-9619) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8243x7_9 : Sum (page 8243) 224 35 49007 := join (a:=224) (n:=32) (m:=3) (z:=58626) (w:=(-9619)) p8243x7_8 p8243x8_9
private theorem p8243x6_9 : Sum (page 8243) 192 67 (-4063) := join (a:=192) (n:=32) (m:=35) (z:=(-53070)) (w:=49007) p8243x6_7 p8243x7_9
private theorem p8243x4_9 : Sum (page 8243) 128 131 11893 := join (a:=128) (n:=64) (m:=67) (z:=15956) (w:=(-4063)) p8243x4_6 p8243x6_9
private theorem p8243x0_9 : Sum (page 8243) 0 259 19 := join (a:=0) (n:=128) (m:=131) (z:=(-11874)) (w:=11893) p8243x0_4 p8243x4_9
private theorem r8243 : Mixed 8243 8244 := rect_one (certify (K:=457) (blocks:=259) (s:=1353) (t:=19) (by decide +kernel) s8243x0_3 p8243x0_9 (by decide +kernel))
private theorem g8243 : Mixed 8244 8263 := from_sparse (skip_interval (n:=19) (w:=0x81604018082e40028081204128089208018080a04) (by decide +kernel))
private theorem s8263x0_1 : Sum (candidate 8263) 1 192 2291 := checked (by decide +kernel)
private theorem s8263x1_2 : Sum (candidate 8263) 193 192 (-6995) := checked (by decide +kernel)
private theorem s8263x2_3 : Sum (candidate 8263) 385 74 5874 := checked (by decide +kernel)
private theorem s8263x1_3 : Sum (candidate 8263) 193 266 (-1121) := join (a:=193) (n:=192) (m:=74) (z:=(-6995)) (w:=5874) s8263x1_2 s8263x2_3
private theorem s8263x0_3 : Sum (candidate 8263) 1 458 1170 := join (a:=1) (n:=192) (m:=266) (z:=2291) (w:=(-1121)) s8263x0_1 s8263x1_3
private theorem p8263x0_1 : Sum (page 8263) 0 32 111490 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8263x1_2 : Sum (page 8263) 32 32 (-89879) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8263x0_2 : Sum (page 8263) 0 64 21611 := join (a:=0) (n:=32) (m:=32) (z:=111490) (w:=(-89879)) p8263x0_1 p8263x1_2
private theorem p8263x2_3 : Sum (page 8263) 64 32 (-114802) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8263x3_4 : Sum (page 8263) 96 32 81398 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8263x2_4 : Sum (page 8263) 64 64 (-33404) := join (a:=64) (n:=32) (m:=32) (z:=(-114802)) (w:=81398) p8263x2_3 p8263x3_4
private theorem p8263x0_4 : Sum (page 8263) 0 128 (-11793) := join (a:=0) (n:=64) (m:=64) (z:=21611) (w:=(-33404)) p8263x0_2 p8263x2_4
private theorem p8263x4_5 : Sum (page 8263) 128 32 12090 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8263x5_6 : Sum (page 8263) 160 32 3987 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8263x4_6 : Sum (page 8263) 128 64 16077 := join (a:=128) (n:=32) (m:=32) (z:=12090) (w:=3987) p8263x4_5 p8263x5_6
private theorem p8263x6_7 : Sum (page 8263) 192 32 (-53047) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8263x7_8 : Sum (page 8263) 224 32 58582 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8263x8_9 : Sum (page 8263) 256 2 (-7782) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8263x7_9 : Sum (page 8263) 224 34 50800 := join (a:=224) (n:=32) (m:=2) (z:=58582) (w:=(-7782)) p8263x7_8 p8263x8_9
private theorem p8263x6_9 : Sum (page 8263) 192 66 (-2247) := join (a:=192) (n:=32) (m:=34) (z:=(-53047)) (w:=50800) p8263x6_7 p8263x7_9
private theorem p8263x4_9 : Sum (page 8263) 128 130 13830 := join (a:=128) (n:=64) (m:=66) (z:=16077) (w:=(-2247)) p8263x4_6 p8263x6_9
private theorem p8263x0_9 : Sum (page 8263) 0 258 2037 := join (a:=0) (n:=128) (m:=130) (z:=(-11793)) (w:=13830) p8263x0_4 p8263x4_9
private theorem r8263 : Mixed 8263 8264 := rect_one (certify (K:=458) (blocks:=258) (s:=1170) (t:=2037) (by decide +kernel) s8263x0_3 p8263x0_9 (by decide +kernel))
private theorem g8263 : Mixed 8264 8269 := from_sparse (skip_interval (n:=5) (w:=0x4038080608) (by decide +kernel))
private theorem s8269x0_1 : Sum (candidate 8269) 1 192 2229 := checked (by decide +kernel)
private theorem s8269x1_2 : Sum (candidate 8269) 193 192 (-6773) := checked (by decide +kernel)
private theorem s8269x2_3 : Sum (candidate 8269) 385 73 5773 := checked (by decide +kernel)
private theorem s8269x1_3 : Sum (candidate 8269) 193 265 (-1000) := join (a:=193) (n:=192) (m:=73) (z:=(-6773)) (w:=5773) s8269x1_2 s8269x2_3
private theorem s8269x0_3 : Sum (candidate 8269) 1 457 1229 := join (a:=1) (n:=192) (m:=265) (z:=2229) (w:=(-1000)) s8269x0_1 s8269x1_3
private theorem p8269x0_1 : Sum (page 8269) 0 32 111401 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8269x1_2 : Sum (page 8269) 32 32 (-89763) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8269x0_2 : Sum (page 8269) 0 64 21638 := join (a:=0) (n:=32) (m:=32) (z:=111401) (w:=(-89763)) p8269x0_1 p8269x1_2
private theorem p8269x2_3 : Sum (page 8269) 64 32 (-114650) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8269x3_4 : Sum (page 8269) 96 32 81320 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8269x2_4 : Sum (page 8269) 64 64 (-33330) := join (a:=64) (n:=32) (m:=32) (z:=(-114650)) (w:=81320) p8269x2_3 p8269x3_4
private theorem p8269x0_4 : Sum (page 8269) 0 128 (-11692) := join (a:=0) (n:=64) (m:=64) (z:=21638) (w:=(-33330)) p8269x0_2 p8269x2_4
private theorem p8269x4_5 : Sum (page 8269) 128 32 12076 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8269x5_6 : Sum (page 8269) 160 32 3891 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8269x4_6 : Sum (page 8269) 128 64 15967 := join (a:=128) (n:=32) (m:=32) (z:=12076) (w:=3891) p8269x4_5 p8269x5_6
private theorem p8269x6_7 : Sum (page 8269) 192 32 (-52930) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8269x7_8 : Sum (page 8269) 224 32 58391 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8269x8_9 : Sum (page 8269) 256 2 (-7765) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8269x7_9 : Sum (page 8269) 224 34 50626 := join (a:=224) (n:=32) (m:=2) (z:=58391) (w:=(-7765)) p8269x7_8 p8269x8_9
private theorem p8269x6_9 : Sum (page 8269) 192 66 (-2304) := join (a:=192) (n:=32) (m:=34) (z:=(-52930)) (w:=50626) p8269x6_7 p8269x7_9
private theorem p8269x4_9 : Sum (page 8269) 128 130 13663 := join (a:=128) (n:=64) (m:=66) (z:=15967) (w:=(-2304)) p8269x4_6 p8269x6_9
private theorem p8269x0_9 : Sum (page 8269) 0 258 1971 := join (a:=0) (n:=128) (m:=130) (z:=(-11692)) (w:=13663) p8269x0_4 p8269x4_9
private theorem r8269 : Mixed 8269 8270 := rect_one (certify (K:=457) (blocks:=258) (s:=1229) (t:=1971) (by decide +kernel) s8269x0_3 p8269x0_9 (by decide +kernel))
private theorem g8269 : Mixed 8270 8273 := from_sparse (skip_interval (n:=3) (w:=0x401202) (by decide +kernel))
private theorem s8273x0_1 : Sum (candidate 8273) 1 192 2382 := checked (by decide +kernel)
private theorem s8273x1_2 : Sum (candidate 8273) 193 192 (-6944) := checked (by decide +kernel)
private theorem s8273x2_3 : Sum (candidate 8273) 385 73 5739 := checked (by decide +kernel)
private theorem s8273x1_3 : Sum (candidate 8273) 193 265 (-1205) := join (a:=193) (n:=192) (m:=73) (z:=(-6944)) (w:=5739) s8273x1_2 s8273x2_3
private theorem s8273x0_3 : Sum (candidate 8273) 1 457 1177 := join (a:=1) (n:=192) (m:=265) (z:=2382) (w:=(-1205)) s8273x0_1 s8273x1_3
private theorem p8273x0_1 : Sum (page 8273) 0 32 111279 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8273x1_2 : Sum (page 8273) 32 32 (-89671) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8273x0_2 : Sum (page 8273) 0 64 21608 := join (a:=0) (n:=32) (m:=32) (z:=111279) (w:=(-89671)) p8273x0_1 p8273x1_2
private theorem p8273x2_3 : Sum (page 8273) 64 32 (-114640) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8273x3_4 : Sum (page 8273) 96 32 81319 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8273x2_4 : Sum (page 8273) 64 64 (-33321) := join (a:=64) (n:=32) (m:=32) (z:=(-114640)) (w:=81319) p8273x2_3 p8273x3_4
private theorem p8273x0_4 : Sum (page 8273) 0 128 (-11713) := join (a:=0) (n:=64) (m:=64) (z:=21608) (w:=(-33321)) p8273x0_2 p8273x2_4
private theorem p8273x4_5 : Sum (page 8273) 128 32 12068 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8273x5_6 : Sum (page 8273) 160 32 3937 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8273x4_6 : Sum (page 8273) 128 64 16005 := join (a:=128) (n:=32) (m:=32) (z:=12068) (w:=3937) p8273x4_5 p8273x5_6
private theorem p8273x6_7 : Sum (page 8273) 192 32 (-52889) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8273x7_8 : Sum (page 8273) 224 32 58386 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8273x8_9 : Sum (page 8273) 256 2 (-7766) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8273x7_9 : Sum (page 8273) 224 34 50620 := join (a:=224) (n:=32) (m:=2) (z:=58386) (w:=(-7766)) p8273x7_8 p8273x8_9
private theorem p8273x6_9 : Sum (page 8273) 192 66 (-2269) := join (a:=192) (n:=32) (m:=34) (z:=(-52889)) (w:=50620) p8273x6_7 p8273x7_9
private theorem p8273x4_9 : Sum (page 8273) 128 130 13736 := join (a:=128) (n:=64) (m:=66) (z:=16005) (w:=(-2269)) p8273x4_6 p8273x6_9
private theorem p8273x0_9 : Sum (page 8273) 0 258 2023 := join (a:=0) (n:=128) (m:=130) (z:=(-11713)) (w:=13736) p8273x0_4 p8273x4_9
private theorem r8273 : Mixed 8273 8274 := rect_one (certify (K:=457) (blocks:=258) (s:=1177) (t:=2023) (by decide +kernel) s8273x0_3 p8273x0_9 (by decide +kernel))
private theorem g8273 : Mixed 8274 8287 := from_sparse (skip_interval (n:=13) (w:=0x2028100602188202202018103202) (by decide +kernel))
private theorem s8287x0_1 : Sum (candidate 8287) 1 192 2005 := checked (by decide +kernel)
private theorem s8287x1_2 : Sum (candidate 8287) 193 192 (-6520) := checked (by decide +kernel)
private theorem s8287x2_3 : Sum (candidate 8287) 385 72 5676 := checked (by decide +kernel)
private theorem s8287x1_3 : Sum (candidate 8287) 193 264 (-844) := join (a:=193) (n:=192) (m:=72) (z:=(-6520)) (w:=5676) s8287x1_2 s8287x2_3
private theorem s8287x0_3 : Sum (candidate 8287) 1 456 1161 := join (a:=1) (n:=192) (m:=264) (z:=2005) (w:=(-844)) s8287x0_1 s8287x1_3
private theorem p8287x0_1 : Sum (page 8287) 0 32 111174 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8287x1_2 : Sum (page 8287) 32 32 (-89554) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8287x0_2 : Sum (page 8287) 0 64 21620 := join (a:=0) (n:=32) (m:=32) (z:=111174) (w:=(-89554)) p8287x0_1 p8287x1_2
private theorem p8287x2_3 : Sum (page 8287) 64 32 (-114437) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8287x3_4 : Sum (page 8287) 96 32 81156 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8287x2_4 : Sum (page 8287) 64 64 (-33281) := join (a:=64) (n:=32) (m:=32) (z:=(-114437)) (w:=81156) p8287x2_3 p8287x3_4
private theorem p8287x0_4 : Sum (page 8287) 0 128 (-11661) := join (a:=0) (n:=64) (m:=64) (z:=21620) (w:=(-33281)) p8287x0_2 p8287x2_4
private theorem p8287x4_5 : Sum (page 8287) 128 32 12007 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8287x5_6 : Sum (page 8287) 160 32 3946 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8287x4_6 : Sum (page 8287) 128 64 15953 := join (a:=128) (n:=32) (m:=32) (z:=12007) (w:=3946) p8287x4_5 p8287x5_6
private theorem p8287x6_7 : Sum (page 8287) 192 32 (-52784) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8287x7_8 : Sum (page 8287) 224 32 58271 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8287x8_9 : Sum (page 8287) 256 2 (-7747) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8287x7_9 : Sum (page 8287) 224 34 50524 := join (a:=224) (n:=32) (m:=2) (z:=58271) (w:=(-7747)) p8287x7_8 p8287x8_9
private theorem p8287x6_9 : Sum (page 8287) 192 66 (-2260) := join (a:=192) (n:=32) (m:=34) (z:=(-52784)) (w:=50524) p8287x6_7 p8287x7_9
private theorem p8287x4_9 : Sum (page 8287) 128 130 13693 := join (a:=128) (n:=64) (m:=66) (z:=15953) (w:=(-2260)) p8287x4_6 p8287x6_9
private theorem p8287x0_9 : Sum (page 8287) 0 258 2032 := join (a:=0) (n:=128) (m:=130) (z:=(-11661)) (w:=13693) p8287x0_4 p8287x4_9
private theorem r8287 : Mixed 8287 8288 := rect_one (certify (K:=456) (blocks:=258) (s:=1161) (t:=2032) (by decide +kernel) s8287x0_3 p8287x0_9 (by decide +kernel))
private theorem g8287 : Mixed 8288 8291 := from_sparse (skip_interval (n:=3) (w:=0x83620) (by decide +kernel))
private theorem s8291x0_1 : Sum (candidate 8291) 1 192 1940 := checked (by decide +kernel)
private theorem s8291x1_2 : Sum (candidate 8291) 193 192 (-6280) := checked (by decide +kernel)
private theorem s8291x2_3 : Sum (candidate 8291) 385 72 5645 := checked (by decide +kernel)
private theorem s8291x1_3 : Sum (candidate 8291) 193 264 (-635) := join (a:=193) (n:=192) (m:=72) (z:=(-6280)) (w:=5645) s8291x1_2 s8291x2_3
private theorem s8291x0_3 : Sum (candidate 8291) 1 456 1305 := join (a:=1) (n:=192) (m:=264) (z:=1940) (w:=(-635)) s8291x0_1 s8291x1_3
private theorem p8291x0_1 : Sum (page 8291) 0 32 111122 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8291x1_2 : Sum (page 8291) 32 32 (-89498) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8291x0_2 : Sum (page 8291) 0 64 21624 := join (a:=0) (n:=32) (m:=32) (z:=111122) (w:=(-89498)) p8291x0_1 p8291x1_2
private theorem p8291x2_3 : Sum (page 8291) 64 32 (-114348) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8291x3_4 : Sum (page 8291) 96 32 81120 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8291x2_4 : Sum (page 8291) 64 64 (-33228) := join (a:=64) (n:=32) (m:=32) (z:=(-114348)) (w:=81120) p8291x2_3 p8291x3_4
private theorem p8291x0_4 : Sum (page 8291) 0 128 (-11604) := join (a:=0) (n:=64) (m:=64) (z:=21624) (w:=(-33228)) p8291x0_2 p8291x2_4
private theorem p8291x4_5 : Sum (page 8291) 128 32 11985 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8291x5_6 : Sum (page 8291) 160 32 3913 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8291x4_6 : Sum (page 8291) 128 64 15898 := join (a:=128) (n:=32) (m:=32) (z:=11985) (w:=3913) p8291x4_5 p8291x5_6
private theorem p8291x6_7 : Sum (page 8291) 192 32 (-52858) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8291x7_8 : Sum (page 8291) 224 32 58206 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8291x8_9 : Sum (page 8291) 256 2 (-7754) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8291x7_9 : Sum (page 8291) 224 34 50452 := join (a:=224) (n:=32) (m:=2) (z:=58206) (w:=(-7754)) p8291x7_8 p8291x8_9
private theorem p8291x6_9 : Sum (page 8291) 192 66 (-2406) := join (a:=192) (n:=32) (m:=34) (z:=(-52858)) (w:=50452) p8291x6_7 p8291x7_9
private theorem p8291x4_9 : Sum (page 8291) 128 130 13492 := join (a:=128) (n:=64) (m:=66) (z:=15898) (w:=(-2406)) p8291x4_6 p8291x6_9
private theorem p8291x0_9 : Sum (page 8291) 0 258 1888 := join (a:=0) (n:=128) (m:=130) (z:=(-11604)) (w:=13492) p8291x0_4 p8291x4_9
private theorem r8291 : Mixed 8291 8292 := rect_one (certify (K:=456) (blocks:=258) (s:=1305) (t:=1888) (by decide +kernel) s8291x0_3 p8291x0_9 (by decide +kernel))
private theorem g8291 : Mixed 8292 8293 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s8293x0_1 : Sum (candidate 8293) 1 192 2170 := checked (by decide +kernel)
private theorem s8293x1_2 : Sum (candidate 8293) 193 192 (-6533) := checked (by decide +kernel)
private theorem s8293x2_3 : Sum (candidate 8293) 385 72 5583 := checked (by decide +kernel)
private theorem s8293x1_3 : Sum (candidate 8293) 193 264 (-950) := join (a:=193) (n:=192) (m:=72) (z:=(-6533)) (w:=5583) s8293x1_2 s8293x2_3
private theorem s8293x0_3 : Sum (candidate 8293) 1 456 1220 := join (a:=1) (n:=192) (m:=264) (z:=2170) (w:=(-950)) s8293x0_1 s8293x1_3
private theorem p8293x0_1 : Sum (page 8293) 0 32 111082 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8293x1_2 : Sum (page 8293) 32 32 (-89523) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8293x0_2 : Sum (page 8293) 0 64 21559 := join (a:=0) (n:=32) (m:=32) (z:=111082) (w:=(-89523)) p8293x0_1 p8293x1_2
private theorem p8293x2_3 : Sum (page 8293) 64 32 (-114359) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8293x3_4 : Sum (page 8293) 96 32 81171 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8293x2_4 : Sum (page 8293) 64 64 (-33188) := join (a:=64) (n:=32) (m:=32) (z:=(-114359)) (w:=81171) p8293x2_3 p8293x3_4
private theorem p8293x0_4 : Sum (page 8293) 0 128 (-11629) := join (a:=0) (n:=64) (m:=64) (z:=21559) (w:=(-33188)) p8293x0_2 p8293x2_4
private theorem p8293x4_5 : Sum (page 8293) 128 32 12077 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8293x5_6 : Sum (page 8293) 160 32 3893 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8293x4_6 : Sum (page 8293) 128 64 15970 := join (a:=128) (n:=32) (m:=32) (z:=12077) (w:=3893) p8293x4_5 p8293x5_6
private theorem p8293x6_7 : Sum (page 8293) 192 32 (-52850) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8293x7_8 : Sum (page 8293) 224 32 58239 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8293x8_9 : Sum (page 8293) 256 2 (-7757) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8293x7_9 : Sum (page 8293) 224 34 50482 := join (a:=224) (n:=32) (m:=2) (z:=58239) (w:=(-7757)) p8293x7_8 p8293x8_9
private theorem p8293x6_9 : Sum (page 8293) 192 66 (-2368) := join (a:=192) (n:=32) (m:=34) (z:=(-52850)) (w:=50482) p8293x6_7 p8293x7_9
private theorem p8293x4_9 : Sum (page 8293) 128 130 13602 := join (a:=128) (n:=64) (m:=66) (z:=15970) (w:=(-2368)) p8293x4_6 p8293x6_9
private theorem p8293x0_9 : Sum (page 8293) 0 258 1973 := join (a:=0) (n:=128) (m:=130) (z:=(-11629)) (w:=13602) p8293x0_4 p8293x4_9
private theorem r8293 : Mixed 8293 8294 := rect_one (certify (K:=456) (blocks:=258) (s:=1220) (t:=1973) (by decide +kernel) s8293x0_3 p8293x0_9 (by decide +kernel))
private theorem g8293 : Mixed 8294 8297 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s8297x0_1 : Sum (candidate 8297) 1 192 2184 := checked (by decide +kernel)
private theorem s8297x1_2 : Sum (candidate 8297) 193 192 (-6623) := checked (by decide +kernel)
private theorem s8297x2_3 : Sum (candidate 8297) 385 72 5608 := checked (by decide +kernel)
private theorem s8297x1_3 : Sum (candidate 8297) 193 264 (-1015) := join (a:=193) (n:=192) (m:=72) (z:=(-6623)) (w:=5608) s8297x1_2 s8297x2_3
private theorem s8297x0_3 : Sum (candidate 8297) 1 456 1169 := join (a:=1) (n:=192) (m:=264) (z:=2184) (w:=(-1015)) s8297x0_1 s8297x1_3
private theorem p8297x0_1 : Sum (page 8297) 0 32 110972 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8297x1_2 : Sum (page 8297) 32 32 (-89466) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8297x0_2 : Sum (page 8297) 0 64 21506 := join (a:=0) (n:=32) (m:=32) (z:=110972) (w:=(-89466)) p8297x0_1 p8297x1_2
private theorem p8297x2_3 : Sum (page 8297) 64 32 (-114301) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8297x3_4 : Sum (page 8297) 96 32 81040 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8297x2_4 : Sum (page 8297) 64 64 (-33261) := join (a:=64) (n:=32) (m:=32) (z:=(-114301)) (w:=81040) p8297x2_3 p8297x3_4
private theorem p8297x0_4 : Sum (page 8297) 0 128 (-11755) := join (a:=0) (n:=64) (m:=64) (z:=21506) (w:=(-33261)) p8297x0_2 p8297x2_4
private theorem p8297x4_5 : Sum (page 8297) 128 32 12039 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8297x5_6 : Sum (page 8297) 160 32 3914 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8297x4_6 : Sum (page 8297) 128 64 15953 := join (a:=128) (n:=32) (m:=32) (z:=12039) (w:=3914) p8297x4_5 p8297x5_6
private theorem p8297x6_7 : Sum (page 8297) 192 32 (-52746) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8297x7_8 : Sum (page 8297) 224 32 58322 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8297x8_9 : Sum (page 8297) 256 2 (-7750) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8297x7_9 : Sum (page 8297) 224 34 50572 := join (a:=224) (n:=32) (m:=2) (z:=58322) (w:=(-7750)) p8297x7_8 p8297x8_9
private theorem p8297x6_9 : Sum (page 8297) 192 66 (-2174) := join (a:=192) (n:=32) (m:=34) (z:=(-52746)) (w:=50572) p8297x6_7 p8297x7_9
private theorem p8297x4_9 : Sum (page 8297) 128 130 13779 := join (a:=128) (n:=64) (m:=66) (z:=15953) (w:=(-2174)) p8297x4_6 p8297x6_9
private theorem p8297x0_9 : Sum (page 8297) 0 258 2024 := join (a:=0) (n:=128) (m:=130) (z:=(-11755)) (w:=13779) p8297x0_4 p8297x4_9
private theorem r8297 : Mixed 8297 8298 := rect_one (certify (K:=456) (blocks:=258) (s:=1169) (t:=2024) (by decide +kernel) s8297x0_3 p8297x0_9 (by decide +kernel))
private theorem g8297 : Mixed 8298 8311 := from_sparse (skip_interval (n:=13) (w:=0x2038101202028402e02018105602) (by decide +kernel))
private theorem s8311x0_1 : Sum (candidate 8311) 1 192 2165 := checked (by decide +kernel)
private theorem s8311x1_2 : Sum (candidate 8311) 193 192 (-6489) := checked (by decide +kernel)
private theorem s8311x2_3 : Sum (candidate 8311) 385 71 5497 := checked (by decide +kernel)
private theorem s8311x1_3 : Sum (candidate 8311) 193 263 (-992) := join (a:=193) (n:=192) (m:=71) (z:=(-6489)) (w:=5497) s8311x1_2 s8311x2_3
private theorem s8311x0_3 : Sum (candidate 8311) 1 455 1173 := join (a:=1) (n:=192) (m:=263) (z:=2165) (w:=(-992)) s8311x0_1 s8311x1_3
private theorem p8311x0_1 : Sum (page 8311) 0 32 110845 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8311x1_2 : Sum (page 8311) 32 32 (-89342) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8311x0_2 : Sum (page 8311) 0 64 21503 := join (a:=0) (n:=32) (m:=32) (z:=110845) (w:=(-89342)) p8311x0_1 p8311x1_2
private theorem p8311x2_3 : Sum (page 8311) 64 32 (-114110) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8311x3_4 : Sum (page 8311) 96 32 80949 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8311x2_4 : Sum (page 8311) 64 64 (-33161) := join (a:=64) (n:=32) (m:=32) (z:=(-114110)) (w:=80949) p8311x2_3 p8311x3_4
private theorem p8311x0_4 : Sum (page 8311) 0 128 (-11658) := join (a:=0) (n:=64) (m:=64) (z:=21503) (w:=(-33161)) p8311x0_2 p8311x2_4
private theorem p8311x4_5 : Sum (page 8311) 128 32 11961 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8311x5_6 : Sum (page 8311) 160 32 3961 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8311x4_6 : Sum (page 8311) 128 64 15922 := join (a:=128) (n:=32) (m:=32) (z:=11961) (w:=3961) p8311x4_5 p8311x5_6
private theorem p8311x6_7 : Sum (page 8311) 192 32 (-52688) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8311x7_8 : Sum (page 8311) 224 32 58178 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8311x8_9 : Sum (page 8311) 256 2 (-7741) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8311x7_9 : Sum (page 8311) 224 34 50437 := join (a:=224) (n:=32) (m:=2) (z:=58178) (w:=(-7741)) p8311x7_8 p8311x8_9
private theorem p8311x6_9 : Sum (page 8311) 192 66 (-2251) := join (a:=192) (n:=32) (m:=34) (z:=(-52688)) (w:=50437) p8311x6_7 p8311x7_9
private theorem p8311x4_9 : Sum (page 8311) 128 130 13671 := join (a:=128) (n:=64) (m:=66) (z:=15922) (w:=(-2251)) p8311x4_6 p8311x6_9
private theorem p8311x0_9 : Sum (page 8311) 0 258 2013 := join (a:=0) (n:=128) (m:=130) (z:=(-11658)) (w:=13671) p8311x0_4 p8311x4_9
private theorem r8311 : Mixed 8311 8312 := rect_one (certify (K:=455) (blocks:=258) (s:=1173) (t:=2013) (by decide +kernel) s8311x0_3 p8311x0_9 (by decide +kernel))
private theorem g8311 : Mixed 8312 8317 := from_sparse (skip_interval (n:=5) (w:=0x4028080608) (by decide +kernel))
private theorem s8317x0_1 : Sum (candidate 8317) 1 192 2075 := checked (by decide +kernel)
private theorem s8317x1_2 : Sum (candidate 8317) 193 192 (-6343) := checked (by decide +kernel)
private theorem s8317x2_3 : Sum (candidate 8317) 385 72 5530 := checked (by decide +kernel)
private theorem s8317x1_3 : Sum (candidate 8317) 193 264 (-813) := join (a:=193) (n:=192) (m:=72) (z:=(-6343)) (w:=5530) s8317x1_2 s8317x2_3
private theorem s8317x0_3 : Sum (candidate 8317) 1 456 1262 := join (a:=1) (n:=192) (m:=264) (z:=2075) (w:=(-813)) s8317x0_1 s8317x1_3
private theorem p8317x0_1 : Sum (page 8317) 0 32 110750 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8317x1_2 : Sum (page 8317) 32 32 (-89250) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8317x0_2 : Sum (page 8317) 0 64 21500 := join (a:=0) (n:=32) (m:=32) (z:=110750) (w:=(-89250)) p8317x0_1 p8317x1_2
private theorem p8317x2_3 : Sum (page 8317) 64 32 (-114020) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8317x3_4 : Sum (page 8317) 96 32 80870 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8317x2_4 : Sum (page 8317) 64 64 (-33150) := join (a:=64) (n:=32) (m:=32) (z:=(-114020)) (w:=80870) p8317x2_3 p8317x3_4
private theorem p8317x0_4 : Sum (page 8317) 0 128 (-11650) := join (a:=0) (n:=64) (m:=64) (z:=21500) (w:=(-33150)) p8317x0_2 p8317x2_4
private theorem p8317x4_5 : Sum (page 8317) 128 32 11999 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8317x5_6 : Sum (page 8317) 160 32 3860 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8317x4_6 : Sum (page 8317) 128 64 15859 := join (a:=128) (n:=32) (m:=32) (z:=11999) (w:=3860) p8317x4_5 p8317x5_6
private theorem p8317x6_7 : Sum (page 8317) 192 32 (-52669) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8317x7_8 : Sum (page 8317) 224 32 58145 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8317x8_9 : Sum (page 8317) 256 1 6382 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8317x7_9 : Sum (page 8317) 224 33 64527 := join (a:=224) (n:=32) (m:=1) (z:=58145) (w:=6382) p8317x7_8 p8317x8_9
private theorem p8317x6_9 : Sum (page 8317) 192 65 11858 := join (a:=192) (n:=32) (m:=33) (z:=(-52669)) (w:=64527) p8317x6_7 p8317x7_9
private theorem p8317x4_9 : Sum (page 8317) 128 129 27717 := join (a:=128) (n:=64) (m:=65) (z:=15859) (w:=11858) p8317x4_6 p8317x6_9
private theorem p8317x0_9 : Sum (page 8317) 0 257 16067 := join (a:=0) (n:=128) (m:=129) (z:=(-11650)) (w:=27717) p8317x0_4 p8317x4_9
private theorem r8317 : Mixed 8317 8318 := rect_one (certify (K:=456) (blocks:=257) (s:=1262) (t:=16067) (by decide +kernel) s8317x0_3 p8317x0_9 (by decide +kernel))
private theorem g8317 : Mixed 8318 8329 := from_sparse (skip_interval (n:=11) (w:=0x201602048100e021a9040602) (by decide +kernel))
private theorem s8329x0_1 : Sum (candidate 8329) 1 192 1869 := checked (by decide +kernel)
private theorem s8329x1_2 : Sum (candidate 8329) 193 192 (-6038) := checked (by decide +kernel)
private theorem s8329x2_3 : Sum (candidate 8329) 385 72 5420 := checked (by decide +kernel)
private theorem s8329x1_3 : Sum (candidate 8329) 193 264 (-618) := join (a:=193) (n:=192) (m:=72) (z:=(-6038)) (w:=5420) s8329x1_2 s8329x2_3
private theorem s8329x0_3 : Sum (candidate 8329) 1 456 1251 := join (a:=1) (n:=192) (m:=264) (z:=1869) (w:=(-618)) s8329x0_1 s8329x1_3
private theorem p8329x0_1 : Sum (page 8329) 0 32 110611 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8329x1_2 : Sum (page 8329) 32 32 (-89130) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8329x0_2 : Sum (page 8329) 0 64 21481 := join (a:=0) (n:=32) (m:=32) (z:=110611) (w:=(-89130)) p8329x0_1 p8329x1_2
private theorem p8329x2_3 : Sum (page 8329) 64 32 (-113794) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8329x3_4 : Sum (page 8329) 96 32 80693 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8329x2_4 : Sum (page 8329) 64 64 (-33101) := join (a:=64) (n:=32) (m:=32) (z:=(-113794)) (w:=80693) p8329x2_3 p8329x3_4
private theorem p8329x0_4 : Sum (page 8329) 0 128 (-11620) := join (a:=0) (n:=64) (m:=64) (z:=21481) (w:=(-33101)) p8329x0_2 p8329x2_4
private theorem p8329x4_5 : Sum (page 8329) 128 32 11949 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8329x5_6 : Sum (page 8329) 160 32 3872 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8329x4_6 : Sum (page 8329) 128 64 15821 := join (a:=128) (n:=32) (m:=32) (z:=11949) (w:=3872) p8329x4_5 p8329x5_6
private theorem p8329x6_7 : Sum (page 8329) 192 32 (-52512) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8329x7_8 : Sum (page 8329) 224 32 58025 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8329x8_9 : Sum (page 8329) 256 1 6364 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8329x7_9 : Sum (page 8329) 224 33 64389 := join (a:=224) (n:=32) (m:=1) (z:=58025) (w:=6364) p8329x7_8 p8329x8_9
private theorem p8329x6_9 : Sum (page 8329) 192 65 11877 := join (a:=192) (n:=32) (m:=33) (z:=(-52512)) (w:=64389) p8329x6_7 p8329x7_9
private theorem p8329x4_9 : Sum (page 8329) 128 129 27698 := join (a:=128) (n:=64) (m:=65) (z:=15821) (w:=11877) p8329x4_6 p8329x6_9
private theorem p8329x0_9 : Sum (page 8329) 0 257 16078 := join (a:=0) (n:=128) (m:=129) (z:=(-11620)) (w:=27698) p8329x0_4 p8329x4_9
private theorem r8329 : Mixed 8329 8330 := rect_one (certify (K:=456) (blocks:=257) (s:=1251) (t:=16078) (by decide +kernel) s8329x0_3 p8329x0_9 (by decide +kernel))
private theorem g8329 : Mixed 8330 8353 := from_sparse (skip_interval (n:=23) (w:=0x800e0201810220202820a202098103e02018400a02068100602) (by decide +kernel))
private theorem s8353x0_1 : Sum (candidate 8353) 1 192 2053 := checked (by decide +kernel)
private theorem s8353x1_2 : Sum (candidate 8353) 193 192 (-6124) := checked (by decide +kernel)
private theorem s8353x2_3 : Sum (candidate 8353) 385 70 5169 := checked (by decide +kernel)
private theorem s8353x1_3 : Sum (candidate 8353) 193 262 (-955) := join (a:=193) (n:=192) (m:=70) (z:=(-6124)) (w:=5169) s8353x1_2 s8353x2_3
private theorem s8353x0_3 : Sum (candidate 8353) 1 454 1098 := join (a:=1) (n:=192) (m:=262) (z:=2053) (w:=(-955)) s8353x0_1 s8353x1_3
private theorem p8353x0_1 : Sum (page 8353) 0 32 110319 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8353x1_2 : Sum (page 8353) 32 32 (-88862) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8353x0_2 : Sum (page 8353) 0 64 21457 := join (a:=0) (n:=32) (m:=32) (z:=110319) (w:=(-88862)) p8353x0_1 p8353x1_2
private theorem p8353x2_3 : Sum (page 8353) 64 32 (-113485) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8353x3_4 : Sum (page 8353) 96 32 80535 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8353x2_4 : Sum (page 8353) 64 64 (-32950) := join (a:=64) (n:=32) (m:=32) (z:=(-113485)) (w:=80535) p8353x2_3 p8353x3_4
private theorem p8353x0_4 : Sum (page 8353) 0 128 (-11493) := join (a:=0) (n:=64) (m:=64) (z:=21457) (w:=(-32950)) p8353x0_2 p8353x2_4
private theorem p8353x4_5 : Sum (page 8353) 128 32 11957 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8353x5_6 : Sum (page 8353) 160 32 3901 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8353x4_6 : Sum (page 8353) 128 64 15858 := join (a:=128) (n:=32) (m:=32) (z:=11957) (w:=3901) p8353x4_5 p8353x5_6
private theorem p8353x6_7 : Sum (page 8353) 192 32 (-52409) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8353x7_8 : Sum (page 8353) 224 32 57846 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8353x8_9 : Sum (page 8353) 256 1 6353 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8353x7_9 : Sum (page 8353) 224 33 64199 := join (a:=224) (n:=32) (m:=1) (z:=57846) (w:=6353) p8353x7_8 p8353x8_9
private theorem p8353x6_9 : Sum (page 8353) 192 65 11790 := join (a:=192) (n:=32) (m:=33) (z:=(-52409)) (w:=64199) p8353x6_7 p8353x7_9
private theorem p8353x4_9 : Sum (page 8353) 128 129 27648 := join (a:=128) (n:=64) (m:=65) (z:=15858) (w:=11790) p8353x4_6 p8353x6_9
private theorem p8353x0_9 : Sum (page 8353) 0 257 16155 := join (a:=0) (n:=128) (m:=129) (z:=(-11493)) (w:=27648) p8353x0_4 p8353x4_9
private theorem r8353 : Mixed 8353 8354 := rect_one (certify (K:=454) (blocks:=257) (s:=1098) (t:=16155) (by decide +kernel) s8353x0_3 p8353x0_9 (by decide +kernel))
private theorem g8353 : Mixed 8354 8363 := from_sparse (skip_interval (n:=9) (w:=0x2048201a021e8100602) (by decide +kernel))
private theorem s8363x0_1 : Sum (candidate 8363) 1 192 1649 := checked (by decide +kernel)
private theorem s8363x1_2 : Sum (candidate 8363) 193 192 (-5597) := checked (by decide +kernel)
private theorem s8363x2_3 : Sum (candidate 8363) 385 70 5260 := checked (by decide +kernel)
private theorem s8363x1_3 : Sum (candidate 8363) 193 262 (-337) := join (a:=193) (n:=192) (m:=70) (z:=(-5597)) (w:=5260) s8363x1_2 s8363x2_3
private theorem s8363x0_3 : Sum (candidate 8363) 1 454 1312 := join (a:=1) (n:=192) (m:=262) (z:=1649) (w:=(-337)) s8363x0_1 s8363x1_3
private theorem p8363x0_1 : Sum (page 8363) 0 32 110155 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8363x1_2 : Sum (page 8363) 32 32 (-88775) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8363x0_2 : Sum (page 8363) 0 64 21380 := join (a:=0) (n:=32) (m:=32) (z:=110155) (w:=(-88775)) p8363x0_1 p8363x1_2
private theorem p8363x2_3 : Sum (page 8363) 64 32 (-113351) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8363x3_4 : Sum (page 8363) 96 32 80373 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8363x2_4 : Sum (page 8363) 64 64 (-32978) := join (a:=64) (n:=32) (m:=32) (z:=(-113351)) (w:=80373) p8363x2_3 p8363x3_4
private theorem p8363x0_4 : Sum (page 8363) 0 128 (-11598) := join (a:=0) (n:=64) (m:=64) (z:=21380) (w:=(-32978)) p8363x0_2 p8363x2_4
private theorem p8363x4_5 : Sum (page 8363) 128 32 11908 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8363x5_6 : Sum (page 8363) 160 32 3917 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8363x4_6 : Sum (page 8363) 128 64 15825 := join (a:=128) (n:=32) (m:=32) (z:=11908) (w:=3917) p8363x4_5 p8363x5_6
private theorem p8363x6_7 : Sum (page 8363) 192 32 (-52400) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8363x7_8 : Sum (page 8363) 224 32 57771 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8363x8_9 : Sum (page 8363) 256 1 6343 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8363x7_9 : Sum (page 8363) 224 33 64114 := join (a:=224) (n:=32) (m:=1) (z:=57771) (w:=6343) p8363x7_8 p8363x8_9
private theorem p8363x6_9 : Sum (page 8363) 192 65 11714 := join (a:=192) (n:=32) (m:=33) (z:=(-52400)) (w:=64114) p8363x6_7 p8363x7_9
private theorem p8363x4_9 : Sum (page 8363) 128 129 27539 := join (a:=128) (n:=64) (m:=65) (z:=15825) (w:=11714) p8363x4_6 p8363x6_9
private theorem p8363x0_9 : Sum (page 8363) 0 257 15941 := join (a:=0) (n:=128) (m:=129) (z:=(-11598)) (w:=27539) p8363x0_4 p8363x4_9
private theorem r8363 : Mixed 8363 8364 := rect_one (certify (K:=454) (blocks:=257) (s:=1312) (t:=15941) (by decide +kernel) s8363x0_3 p8363x0_9 (by decide +kernel))
private theorem g8363 : Mixed 8364 8369 := from_sparse (skip_interval (n:=5) (w:=0x10018080a04) (by decide +kernel))
private theorem s8369x0_1 : Sum (candidate 8369) 1 192 1840 := checked (by decide +kernel)
private theorem s8369x1_2 : Sum (candidate 8369) 193 192 (-5761) := checked (by decide +kernel)
private theorem s8369x2_3 : Sum (candidate 8369) 385 70 5132 := checked (by decide +kernel)
private theorem s8369x1_3 : Sum (candidate 8369) 193 262 (-629) := join (a:=193) (n:=192) (m:=70) (z:=(-5761)) (w:=5132) s8369x1_2 s8369x2_3
private theorem s8369x0_3 : Sum (candidate 8369) 1 454 1211 := join (a:=1) (n:=192) (m:=262) (z:=1840) (w:=(-629)) s8369x0_1 s8369x1_3
private theorem p8369x0_1 : Sum (page 8369) 0 32 110069 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8369x1_2 : Sum (page 8369) 32 32 (-88676) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8369x0_2 : Sum (page 8369) 0 64 21393 := join (a:=0) (n:=32) (m:=32) (z:=110069) (w:=(-88676)) p8369x0_1 p8369x1_2
private theorem p8369x2_3 : Sum (page 8369) 64 32 (-113284) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8369x3_4 : Sum (page 8369) 96 32 80374 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8369x2_4 : Sum (page 8369) 64 64 (-32910) := join (a:=64) (n:=32) (m:=32) (z:=(-113284)) (w:=80374) p8369x2_3 p8369x3_4
private theorem p8369x0_4 : Sum (page 8369) 0 128 (-11517) := join (a:=0) (n:=64) (m:=64) (z:=21393) (w:=(-32910)) p8369x0_2 p8369x2_4
private theorem p8369x4_5 : Sum (page 8369) 128 32 11934 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8369x5_6 : Sum (page 8369) 160 32 3842 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8369x4_6 : Sum (page 8369) 128 64 15776 := join (a:=128) (n:=32) (m:=32) (z:=11934) (w:=3842) p8369x4_5 p8369x5_6
private theorem p8369x6_7 : Sum (page 8369) 192 32 (-52283) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8369x7_8 : Sum (page 8369) 224 32 57723 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8369x8_9 : Sum (page 8369) 256 1 6343 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8369x7_9 : Sum (page 8369) 224 33 64066 := join (a:=224) (n:=32) (m:=1) (z:=57723) (w:=6343) p8369x7_8 p8369x8_9
private theorem p8369x6_9 : Sum (page 8369) 192 65 11783 := join (a:=192) (n:=32) (m:=33) (z:=(-52283)) (w:=64066) p8369x6_7 p8369x7_9
private theorem p8369x4_9 : Sum (page 8369) 128 129 27559 := join (a:=128) (n:=64) (m:=65) (z:=15776) (w:=11783) p8369x4_6 p8369x6_9
private theorem p8369x0_9 : Sum (page 8369) 0 257 16042 := join (a:=0) (n:=128) (m:=129) (z:=(-11517)) (w:=27559) p8369x0_4 p8369x4_9
private theorem r8369 : Mixed 8369 8370 := rect_one (certify (K:=454) (blocks:=257) (s:=1211) (t:=16042) (by decide +kernel) s8369x0_3 p8369x0_9 (by decide +kernel))
private theorem g8369 : Mixed 8370 8377 := from_sparse (skip_interval (n:=7) (w:=0x208602018101602) (by decide +kernel))
private theorem s8377x0_1 : Sum (candidate 8377) 1 192 1747 := checked (by decide +kernel)
private theorem s8377x1_2 : Sum (candidate 8377) 193 192 (-5696) := checked (by decide +kernel)
private theorem s8377x2_3 : Sum (candidate 8377) 385 69 5128 := checked (by decide +kernel)
private theorem s8377x1_3 : Sum (candidate 8377) 193 261 (-568) := join (a:=193) (n:=192) (m:=69) (z:=(-5696)) (w:=5128) s8377x1_2 s8377x2_3
private theorem s8377x0_3 : Sum (candidate 8377) 1 453 1179 := join (a:=1) (n:=192) (m:=261) (z:=1747) (w:=(-568)) s8377x0_1 s8377x1_3
private theorem p8377x0_1 : Sum (page 8377) 0 32 109949 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8377x1_2 : Sum (page 8377) 32 32 (-88607) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8377x0_2 : Sum (page 8377) 0 64 21342 := join (a:=0) (n:=32) (m:=32) (z:=109949) (w:=(-88607)) p8377x0_1 p8377x1_2
private theorem p8377x2_3 : Sum (page 8377) 64 32 (-113192) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8377x3_4 : Sum (page 8377) 96 32 80292 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8377x2_4 : Sum (page 8377) 64 64 (-32900) := join (a:=64) (n:=32) (m:=32) (z:=(-113192)) (w:=80292) p8377x2_3 p8377x3_4
private theorem p8377x0_4 : Sum (page 8377) 0 128 (-11558) := join (a:=0) (n:=64) (m:=64) (z:=21342) (w:=(-32900)) p8377x0_2 p8377x2_4
private theorem p8377x4_5 : Sum (page 8377) 128 32 11893 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8377x5_6 : Sum (page 8377) 160 32 3963 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8377x4_6 : Sum (page 8377) 128 64 15856 := join (a:=128) (n:=32) (m:=32) (z:=11893) (w:=3963) p8377x4_5 p8377x5_6
private theorem p8377x6_7 : Sum (page 8377) 192 32 (-52301) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8377x7_8 : Sum (page 8377) 224 32 57692 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8377x8_9 : Sum (page 8377) 256 1 6347 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8377x7_9 : Sum (page 8377) 224 33 64039 := join (a:=224) (n:=32) (m:=1) (z:=57692) (w:=6347) p8377x7_8 p8377x8_9
private theorem p8377x6_9 : Sum (page 8377) 192 65 11738 := join (a:=192) (n:=32) (m:=33) (z:=(-52301)) (w:=64039) p8377x6_7 p8377x7_9
private theorem p8377x4_9 : Sum (page 8377) 128 129 27594 := join (a:=128) (n:=64) (m:=65) (z:=15856) (w:=11738) p8377x4_6 p8377x6_9
private theorem p8377x0_9 : Sum (page 8377) 0 257 16036 := join (a:=0) (n:=128) (m:=129) (z:=(-11558)) (w:=27594) p8377x0_4 p8377x4_9
private theorem r8377 : Mixed 8377 8378 := rect_one (certify (K:=453) (blocks:=257) (s:=1179) (t:=16036) (by decide +kernel) s8377x0_3 p8377x0_9 (by decide +kernel))
private theorem g8377 : Mixed 8378 8387 := from_sparse (skip_interval (n:=9) (w:=0x201900a6020e8101202) (by decide +kernel))
private theorem s8387x0_1 : Sum (candidate 8387) 1 192 1808 := checked (by decide +kernel)
private theorem s8387x1_2 : Sum (candidate 8387) 193 192 (-5521) := checked (by decide +kernel)
private theorem s8387x2_3 : Sum (candidate 8387) 385 70 4966 := checked (by decide +kernel)
private theorem s8387x1_3 : Sum (candidate 8387) 193 262 (-555) := join (a:=193) (n:=192) (m:=70) (z:=(-5521)) (w:=4966) s8387x1_2 s8387x2_3
private theorem s8387x0_3 : Sum (candidate 8387) 1 454 1253 := join (a:=1) (n:=192) (m:=262) (z:=1808) (w:=(-555)) s8387x0_1 s8387x1_3
private theorem p8387x0_1 : Sum (page 8387) 0 32 109881 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8387x1_2 : Sum (page 8387) 32 32 (-88512) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8387x0_2 : Sum (page 8387) 0 64 21369 := join (a:=0) (n:=32) (m:=32) (z:=109881) (w:=(-88512)) p8387x0_1 p8387x1_2
private theorem p8387x2_3 : Sum (page 8387) 64 32 (-113014) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8387x3_4 : Sum (page 8387) 96 32 80182 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8387x2_4 : Sum (page 8387) 64 64 (-32832) := join (a:=64) (n:=32) (m:=32) (z:=(-113014)) (w:=80182) p8387x2_3 p8387x3_4
private theorem p8387x0_4 : Sum (page 8387) 0 128 (-11463) := join (a:=0) (n:=64) (m:=64) (z:=21369) (w:=(-32832)) p8387x0_2 p8387x2_4
private theorem p8387x4_5 : Sum (page 8387) 128 32 11879 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8387x5_6 : Sum (page 8387) 160 32 3830 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8387x4_6 : Sum (page 8387) 128 64 15709 := join (a:=128) (n:=32) (m:=32) (z:=11879) (w:=3830) p8387x4_5 p8387x5_6
private theorem p8387x6_7 : Sum (page 8387) 192 32 (-52232) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8387x7_8 : Sum (page 8387) 224 32 57630 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8387x6_8 : Sum (page 8387) 192 64 5398 := join (a:=192) (n:=32) (m:=32) (z:=(-52232)) (w:=57630) p8387x6_7 p8387x7_8
private theorem p8387x4_8 : Sum (page 8387) 128 128 21107 := join (a:=128) (n:=64) (m:=64) (z:=15709) (w:=5398) p8387x4_6 p8387x6_8
private theorem p8387x0_8 : Sum (page 8387) 0 256 9644 := join (a:=0) (n:=128) (m:=128) (z:=(-11463)) (w:=21107) p8387x0_4 p8387x4_8
private theorem r8387 : Mixed 8387 8388 := rect_one (certify (K:=454) (blocks:=256) (s:=1253) (t:=9644) (by decide +kernel) s8387x0_3 p8387x0_8 (by decide +kernel))
private theorem g8387 : Mixed 8388 8389 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s8389x0_1 : Sum (candidate 8389) 1 192 1671 := checked (by decide +kernel)
private theorem s8389x1_2 : Sum (candidate 8389) 193 192 (-5442) := checked (by decide +kernel)
private theorem s8389x2_3 : Sum (candidate 8389) 385 70 4981 := checked (by decide +kernel)
private theorem s8389x1_3 : Sum (candidate 8389) 193 262 (-461) := join (a:=193) (n:=192) (m:=70) (z:=(-5442)) (w:=4981) s8389x1_2 s8389x2_3
private theorem s8389x0_3 : Sum (candidate 8389) 1 454 1210 := join (a:=1) (n:=192) (m:=262) (z:=1671) (w:=(-461)) s8389x0_1 s8389x1_3
private theorem p8389x0_1 : Sum (page 8389) 0 32 109831 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8389x1_2 : Sum (page 8389) 32 32 (-88508) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8389x0_2 : Sum (page 8389) 0 64 21323 := join (a:=0) (n:=32) (m:=32) (z:=109831) (w:=(-88508)) p8389x0_1 p8389x1_2
private theorem p8389x2_3 : Sum (page 8389) 64 32 (-113041) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8389x3_4 : Sum (page 8389) 96 32 80208 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8389x2_4 : Sum (page 8389) 64 64 (-32833) := join (a:=64) (n:=32) (m:=32) (z:=(-113041)) (w:=80208) p8389x2_3 p8389x3_4
private theorem p8389x0_4 : Sum (page 8389) 0 128 (-11510) := join (a:=0) (n:=64) (m:=64) (z:=21323) (w:=(-32833)) p8389x0_2 p8389x2_4
private theorem p8389x4_5 : Sum (page 8389) 128 32 11948 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8389x5_6 : Sum (page 8389) 160 32 3867 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8389x4_6 : Sum (page 8389) 128 64 15815 := join (a:=128) (n:=32) (m:=32) (z:=11948) (w:=3867) p8389x4_5 p8389x5_6
private theorem p8389x6_7 : Sum (page 8389) 192 32 (-52225) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8389x7_8 : Sum (page 8389) 224 32 57607 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8389x6_8 : Sum (page 8389) 192 64 5382 := join (a:=192) (n:=32) (m:=32) (z:=(-52225)) (w:=57607) p8389x6_7 p8389x7_8
private theorem p8389x4_8 : Sum (page 8389) 128 128 21197 := join (a:=128) (n:=64) (m:=64) (z:=15815) (w:=5382) p8389x4_6 p8389x6_8
private theorem p8389x0_8 : Sum (page 8389) 0 256 9687 := join (a:=0) (n:=128) (m:=128) (z:=(-11510)) (w:=21197) p8389x0_4 p8389x4_8
private theorem r8389 : Mixed 8389 8390 := rect_one (certify (K:=454) (blocks:=256) (s:=1210) (t:=9687) (by decide +kernel) s8389x0_3 p8389x0_8 (by decide +kernel))
private theorem g8389 : Mixed 8390 8419 := from_sparse (skip_interval (n:=29) (w:=0x2098801202178101a02018200e020281006020f8404a020d8100a02038200602) (by decide +kernel))
private theorem s8419x0_1 : Sum (candidate 8419) 1 192 1683 := checked (by decide +kernel)
private theorem s8419x1_2 : Sum (candidate 8419) 193 192 (-5167) := checked (by decide +kernel)
private theorem s8419x2_3 : Sum (candidate 8419) 385 69 4826 := checked (by decide +kernel)
private theorem s8419x1_3 : Sum (candidate 8419) 193 261 (-341) := join (a:=193) (n:=192) (m:=69) (z:=(-5167)) (w:=4826) s8419x1_2 s8419x2_3
private theorem s8419x0_3 : Sum (candidate 8419) 1 453 1342 := join (a:=1) (n:=192) (m:=261) (z:=1683) (w:=(-341)) s8419x0_1 s8419x1_3
private theorem p8419x0_1 : Sum (page 8419) 0 32 109432 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8419x1_2 : Sum (page 8419) 32 32 (-88150) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8419x0_2 : Sum (page 8419) 0 64 21282 := join (a:=0) (n:=32) (m:=32) (z:=109432) (w:=(-88150)) p8419x0_1 p8419x1_2
private theorem p8419x2_3 : Sum (page 8419) 64 32 (-112618) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8419x3_4 : Sum (page 8419) 96 32 79878 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8419x2_4 : Sum (page 8419) 64 64 (-32740) := join (a:=64) (n:=32) (m:=32) (z:=(-112618)) (w:=79878) p8419x2_3 p8419x3_4
private theorem p8419x0_4 : Sum (page 8419) 0 128 (-11458) := join (a:=0) (n:=64) (m:=64) (z:=21282) (w:=(-32740)) p8419x0_2 p8419x2_4
private theorem p8419x4_5 : Sum (page 8419) 128 32 11842 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8419x5_6 : Sum (page 8419) 160 32 3845 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8419x4_6 : Sum (page 8419) 128 64 15687 := join (a:=128) (n:=32) (m:=32) (z:=11842) (w:=3845) p8419x4_5 p8419x5_6
private theorem p8419x6_7 : Sum (page 8419) 192 32 (-52053) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8419x7_8 : Sum (page 8419) 224 32 57355 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8419x6_8 : Sum (page 8419) 192 64 5302 := join (a:=192) (n:=32) (m:=32) (z:=(-52053)) (w:=57355) p8419x6_7 p8419x7_8
private theorem p8419x4_8 : Sum (page 8419) 128 128 20989 := join (a:=128) (n:=64) (m:=64) (z:=15687) (w:=5302) p8419x4_6 p8419x6_8
private theorem p8419x0_8 : Sum (page 8419) 0 256 9531 := join (a:=0) (n:=128) (m:=128) (z:=(-11458)) (w:=20989) p8419x0_4 p8419x4_8
private theorem r8419 : Mixed 8419 8420 := rect_one (certify (K:=453) (blocks:=256) (s:=1342) (t:=9531) (by decide +kernel) s8419x0_3 p8419x0_8 (by decide +kernel))
private theorem g8419 : Mixed 8420 8423 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s8423x0_1 : Sum (candidate 8423) 1 192 1606 := checked (by decide +kernel)
private theorem s8423x1_2 : Sum (candidate 8423) 193 192 (-5244) := checked (by decide +kernel)
private theorem s8423x2_3 : Sum (candidate 8423) 385 68 4768 := checked (by decide +kernel)
private theorem s8423x1_3 : Sum (candidate 8423) 193 260 (-476) := join (a:=193) (n:=192) (m:=68) (z:=(-5244)) (w:=4768) s8423x1_2 s8423x2_3
private theorem s8423x0_3 : Sum (candidate 8423) 1 452 1130 := join (a:=1) (n:=192) (m:=260) (z:=1606) (w:=(-476)) s8423x0_1 s8423x1_3
private theorem p8423x0_1 : Sum (page 8423) 0 32 109341 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8423x1_2 : Sum (page 8423) 32 32 (-88111) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8423x0_2 : Sum (page 8423) 0 64 21230 := join (a:=0) (n:=32) (m:=32) (z:=109341) (w:=(-88111)) p8423x0_1 p8423x1_2
private theorem p8423x2_3 : Sum (page 8423) 64 32 (-112634) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8423x3_4 : Sum (page 8423) 96 32 79864 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8423x2_4 : Sum (page 8423) 64 64 (-32770) := join (a:=64) (n:=32) (m:=32) (z:=(-112634)) (w:=79864) p8423x2_3 p8423x3_4
private theorem p8423x0_4 : Sum (page 8423) 0 128 (-11540) := join (a:=0) (n:=64) (m:=64) (z:=21230) (w:=(-32770)) p8423x0_2 p8423x2_4
private theorem p8423x4_5 : Sum (page 8423) 128 32 11912 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8423x5_6 : Sum (page 8423) 160 32 3853 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8423x4_6 : Sum (page 8423) 128 64 15765 := join (a:=128) (n:=32) (m:=32) (z:=11912) (w:=3853) p8423x4_5 p8423x5_6
private theorem p8423x6_7 : Sum (page 8423) 192 32 (-51948) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8423x7_8 : Sum (page 8423) 224 32 57442 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8423x6_8 : Sum (page 8423) 192 64 5494 := join (a:=192) (n:=32) (m:=32) (z:=(-51948)) (w:=57442) p8423x6_7 p8423x7_8
private theorem p8423x4_8 : Sum (page 8423) 128 128 21259 := join (a:=128) (n:=64) (m:=64) (z:=15765) (w:=5494) p8423x4_6 p8423x6_8
private theorem p8423x0_8 : Sum (page 8423) 0 256 9719 := join (a:=0) (n:=128) (m:=128) (z:=(-11540)) (w:=21259) p8423x0_4 p8423x4_8
private theorem r8423 : Mixed 8423 8424 := rect_one (certify (K:=452) (blocks:=256) (s:=1130) (t:=9719) (by decide +kernel) s8423x0_3 p8423x0_8 (by decide +kernel))
private theorem g8423 : Mixed 8424 8429 := from_sparse (skip_interval (n:=5) (w:=0x4018083208) (by decide +kernel))
private theorem s8429x0_1 : Sum (candidate 8429) 1 192 1605 := checked (by decide +kernel)
private theorem s8429x1_2 : Sum (candidate 8429) 193 192 (-4925) := checked (by decide +kernel)
private theorem s8429x2_3 : Sum (candidate 8429) 385 68 4657 := checked (by decide +kernel)
private theorem s8429x1_3 : Sum (candidate 8429) 193 260 (-268) := join (a:=193) (n:=192) (m:=68) (z:=(-4925)) (w:=4657) s8429x1_2 s8429x2_3
private theorem s8429x0_3 : Sum (candidate 8429) 1 452 1337 := join (a:=1) (n:=192) (m:=260) (z:=1605) (w:=(-268)) s8429x0_1 s8429x1_3
private theorem p8429x0_1 : Sum (page 8429) 0 32 109242 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8429x1_2 : Sum (page 8429) 32 32 (-88008) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8429x0_2 : Sum (page 8429) 0 64 21234 := join (a:=0) (n:=32) (m:=32) (z:=109242) (w:=(-88008)) p8429x0_1 p8429x1_2
private theorem p8429x2_3 : Sum (page 8429) 64 32 (-112557) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8429x3_4 : Sum (page 8429) 96 32 79837 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8429x2_4 : Sum (page 8429) 64 64 (-32720) := join (a:=64) (n:=32) (m:=32) (z:=(-112557)) (w:=79837) p8429x2_3 p8429x3_4
private theorem p8429x0_4 : Sum (page 8429) 0 128 (-11486) := join (a:=0) (n:=64) (m:=64) (z:=21234) (w:=(-32720)) p8429x0_2 p8429x2_4
private theorem p8429x4_5 : Sum (page 8429) 128 32 11800 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8429x5_6 : Sum (page 8429) 160 32 3829 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8429x4_6 : Sum (page 8429) 128 64 15629 := join (a:=128) (n:=32) (m:=32) (z:=11800) (w:=3829) p8429x4_5 p8429x5_6
private theorem p8429x6_7 : Sum (page 8429) 192 32 (-51991) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8429x7_8 : Sum (page 8429) 224 32 57360 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8429x6_8 : Sum (page 8429) 192 64 5369 := join (a:=192) (n:=32) (m:=32) (z:=(-51991)) (w:=57360) p8429x6_7 p8429x7_8
private theorem p8429x4_8 : Sum (page 8429) 128 128 20998 := join (a:=128) (n:=64) (m:=64) (z:=15629) (w:=5369) p8429x4_6 p8429x6_8
private theorem p8429x0_8 : Sum (page 8429) 0 256 9512 := join (a:=0) (n:=128) (m:=128) (z:=(-11486)) (w:=20998) p8429x0_4 p8429x4_8
private theorem r8429 : Mixed 8429 8430 := rect_one (certify (K:=452) (blocks:=256) (s:=1337) (t:=9512) (by decide +kernel) s8429x0_3 p8429x0_8 (by decide +kernel))
private theorem g8429 : Mixed 8430 8431 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem h0_1 : Mixed 8009 8010 := r8009
private theorem h1_2 : Mixed 8010 8011 := g8009
private theorem h0_2 : Mixed 8009 8011 := mixed_join (b:=8010) h0_1 h1_2
private theorem h2_3 : Mixed 8011 8012 := r8011
private theorem h3_4 : Mixed 8012 8017 := g8011
private theorem h4_5 : Mixed 8017 8018 := r8017
private theorem h3_5 : Mixed 8012 8018 := mixed_join (b:=8017) h3_4 h4_5
private theorem h2_5 : Mixed 8011 8018 := mixed_join (b:=8012) h2_3 h3_5
private theorem h0_5 : Mixed 8009 8018 := mixed_join (b:=8011) h0_2 h2_5
private theorem h5_6 : Mixed 8018 8039 := g8017
private theorem h6_7 : Mixed 8039 8040 := r8039
private theorem h7_8 : Mixed 8040 8053 := g8039
private theorem h6_8 : Mixed 8039 8053 := mixed_join (b:=8040) h6_7 h7_8
private theorem h5_8 : Mixed 8018 8053 := mixed_join (b:=8039) h5_6 h6_8
private theorem h8_9 : Mixed 8053 8054 := r8053
private theorem h9_10 : Mixed 8054 8059 := g8053
private theorem h10_11 : Mixed 8059 8060 := r8059
private theorem h9_11 : Mixed 8054 8060 := mixed_join (b:=8059) h9_10 h10_11
private theorem h8_11 : Mixed 8053 8060 := mixed_join (b:=8054) h8_9 h9_11
private theorem h5_11 : Mixed 8018 8060 := mixed_join (b:=8053) h5_8 h8_11
private theorem h0_11 : Mixed 8009 8060 := mixed_join (b:=8018) h0_5 h5_11
private theorem h11_12 : Mixed 8060 8069 := g8059
private theorem h12_13 : Mixed 8069 8070 := r8069
private theorem h13_14 : Mixed 8070 8081 := g8069
private theorem h12_14 : Mixed 8069 8081 := mixed_join (b:=8070) h12_13 h13_14
private theorem h11_14 : Mixed 8060 8081 := mixed_join (b:=8069) h11_12 h12_14
private theorem h14_15 : Mixed 8081 8082 := r8081
private theorem h15_16 : Mixed 8082 8087 := g8081
private theorem h16_17 : Mixed 8087 8088 := r8087
private theorem h15_17 : Mixed 8082 8088 := mixed_join (b:=8087) h15_16 h16_17
private theorem h14_17 : Mixed 8081 8088 := mixed_join (b:=8082) h14_15 h15_17
private theorem h11_17 : Mixed 8060 8088 := mixed_join (b:=8081) h11_14 h14_17
private theorem h17_18 : Mixed 8088 8089 := g8087
private theorem h18_19 : Mixed 8089 8090 := r8089
private theorem h19_20 : Mixed 8090 8093 := g8089
private theorem h18_20 : Mixed 8089 8093 := mixed_join (b:=8090) h18_19 h19_20
private theorem h17_20 : Mixed 8088 8093 := mixed_join (b:=8089) h17_18 h18_20
private theorem h20_21 : Mixed 8093 8094 := r8093
private theorem h21_22 : Mixed 8094 8101 := g8093
private theorem h22_23 : Mixed 8101 8102 := r8101
private theorem h21_23 : Mixed 8094 8102 := mixed_join (b:=8101) h21_22 h22_23
private theorem h20_23 : Mixed 8093 8102 := mixed_join (b:=8094) h20_21 h21_23
private theorem h17_23 : Mixed 8088 8102 := mixed_join (b:=8093) h17_20 h20_23
private theorem h11_23 : Mixed 8060 8102 := mixed_join (b:=8088) h11_17 h17_23
private theorem h0_23 : Mixed 8009 8102 := mixed_join (b:=8060) h0_11 h11_23
private theorem h23_24 : Mixed 8102 8111 := g8101
private theorem h24_25 : Mixed 8111 8112 := r8111
private theorem h25_26 : Mixed 8112 8117 := g8111
private theorem h24_26 : Mixed 8111 8117 := mixed_join (b:=8112) h24_25 h25_26
private theorem h23_26 : Mixed 8102 8117 := mixed_join (b:=8111) h23_24 h24_26
private theorem h26_27 : Mixed 8117 8118 := r8117
private theorem h27_28 : Mixed 8118 8123 := g8117
private theorem h28_29 : Mixed 8123 8124 := r8123
private theorem h27_29 : Mixed 8118 8124 := mixed_join (b:=8123) h27_28 h28_29
private theorem h26_29 : Mixed 8117 8124 := mixed_join (b:=8118) h26_27 h27_29
private theorem h23_29 : Mixed 8102 8124 := mixed_join (b:=8117) h23_26 h26_29
private theorem h29_30 : Mixed 8124 8147 := g8123
private theorem h30_31 : Mixed 8147 8148 := r8147
private theorem h31_32 : Mixed 8148 8161 := g8147
private theorem h30_32 : Mixed 8147 8161 := mixed_join (b:=8148) h30_31 h31_32
private theorem h29_32 : Mixed 8124 8161 := mixed_join (b:=8147) h29_30 h30_32
private theorem h32_33 : Mixed 8161 8162 := r8161
private theorem h33_34 : Mixed 8162 8167 := g8161
private theorem h34_35 : Mixed 8167 8168 := r8167
private theorem h33_35 : Mixed 8162 8168 := mixed_join (b:=8167) h33_34 h34_35
private theorem h32_35 : Mixed 8161 8168 := mixed_join (b:=8162) h32_33 h33_35
private theorem h29_35 : Mixed 8124 8168 := mixed_join (b:=8161) h29_32 h32_35
private theorem h23_35 : Mixed 8102 8168 := mixed_join (b:=8124) h23_29 h29_35
private theorem h35_36 : Mixed 8168 8171 := g8167
private theorem h36_37 : Mixed 8171 8172 := r8171
private theorem h37_38 : Mixed 8172 8179 := g8171
private theorem h36_38 : Mixed 8171 8179 := mixed_join (b:=8172) h36_37 h37_38
private theorem h35_38 : Mixed 8168 8179 := mixed_join (b:=8171) h35_36 h36_38
private theorem h38_39 : Mixed 8179 8180 := r8179
private theorem h39_40 : Mixed 8180 8191 := g8179
private theorem h40_41 : Mixed 8191 8192 := r8191
private theorem h39_41 : Mixed 8180 8192 := mixed_join (b:=8191) h39_40 h40_41
private theorem h38_41 : Mixed 8179 8192 := mixed_join (b:=8180) h38_39 h39_41
private theorem h35_41 : Mixed 8168 8192 := mixed_join (b:=8179) h35_38 h38_41
private theorem h41_42 : Mixed 8192 8193 := r8192
private theorem h42_43 : Mixed 8193 8209 := g8192
private theorem h43_44 : Mixed 8209 8210 := r8209
private theorem h42_44 : Mixed 8193 8210 := mixed_join (b:=8209) h42_43 h43_44
private theorem h41_44 : Mixed 8192 8210 := mixed_join (b:=8193) h41_42 h42_44
private theorem h44_45 : Mixed 8210 8219 := g8209
private theorem h45_46 : Mixed 8219 8220 := r8219
private theorem h46_47 : Mixed 8220 8221 := g8219
private theorem h45_47 : Mixed 8219 8221 := mixed_join (b:=8220) h45_46 h46_47
private theorem h44_47 : Mixed 8210 8221 := mixed_join (b:=8219) h44_45 h45_47
private theorem h41_47 : Mixed 8192 8221 := mixed_join (b:=8210) h41_44 h44_47
private theorem h35_47 : Mixed 8168 8221 := mixed_join (b:=8192) h35_41 h41_47
private theorem h23_47 : Mixed 8102 8221 := mixed_join (b:=8168) h23_35 h35_47
private theorem h0_47 : Mixed 8009 8221 := mixed_join (b:=8102) h0_23 h23_47
private theorem h47_48 : Mixed 8221 8222 := r8221
private theorem h48_49 : Mixed 8222 8231 := g8221
private theorem h49_50 : Mixed 8231 8232 := r8231
private theorem h48_50 : Mixed 8222 8232 := mixed_join (b:=8231) h48_49 h49_50
private theorem h47_50 : Mixed 8221 8232 := mixed_join (b:=8222) h47_48 h48_50
private theorem h50_51 : Mixed 8232 8233 := g8231
private theorem h51_52 : Mixed 8233 8234 := r8233
private theorem h52_53 : Mixed 8234 8237 := g8233
private theorem h51_53 : Mixed 8233 8237 := mixed_join (b:=8234) h51_52 h52_53
private theorem h50_53 : Mixed 8232 8237 := mixed_join (b:=8233) h50_51 h51_53
private theorem h47_53 : Mixed 8221 8237 := mixed_join (b:=8232) h47_50 h50_53
private theorem h53_54 : Mixed 8237 8238 := r8237
private theorem h54_55 : Mixed 8238 8243 := g8237
private theorem h55_56 : Mixed 8243 8244 := r8243
private theorem h54_56 : Mixed 8238 8244 := mixed_join (b:=8243) h54_55 h55_56
private theorem h53_56 : Mixed 8237 8244 := mixed_join (b:=8238) h53_54 h54_56
private theorem h56_57 : Mixed 8244 8263 := g8243
private theorem h57_58 : Mixed 8263 8264 := r8263
private theorem h58_59 : Mixed 8264 8269 := g8263
private theorem h57_59 : Mixed 8263 8269 := mixed_join (b:=8264) h57_58 h58_59
private theorem h56_59 : Mixed 8244 8269 := mixed_join (b:=8263) h56_57 h57_59
private theorem h53_59 : Mixed 8237 8269 := mixed_join (b:=8244) h53_56 h56_59
private theorem h47_59 : Mixed 8221 8269 := mixed_join (b:=8237) h47_53 h53_59
private theorem h59_60 : Mixed 8269 8270 := r8269
private theorem h60_61 : Mixed 8270 8273 := g8269
private theorem h61_62 : Mixed 8273 8274 := r8273
private theorem h60_62 : Mixed 8270 8274 := mixed_join (b:=8273) h60_61 h61_62
private theorem h59_62 : Mixed 8269 8274 := mixed_join (b:=8270) h59_60 h60_62
private theorem h62_63 : Mixed 8274 8287 := g8273
private theorem h63_64 : Mixed 8287 8288 := r8287
private theorem h64_65 : Mixed 8288 8291 := g8287
private theorem h63_65 : Mixed 8287 8291 := mixed_join (b:=8288) h63_64 h64_65
private theorem h62_65 : Mixed 8274 8291 := mixed_join (b:=8287) h62_63 h63_65
private theorem h59_65 : Mixed 8269 8291 := mixed_join (b:=8274) h59_62 h62_65
private theorem h65_66 : Mixed 8291 8292 := r8291
private theorem h66_67 : Mixed 8292 8293 := g8291
private theorem h67_68 : Mixed 8293 8294 := r8293
private theorem h66_68 : Mixed 8292 8294 := mixed_join (b:=8293) h66_67 h67_68
private theorem h65_68 : Mixed 8291 8294 := mixed_join (b:=8292) h65_66 h66_68
private theorem h68_69 : Mixed 8294 8297 := g8293
private theorem h69_70 : Mixed 8297 8298 := r8297
private theorem h70_71 : Mixed 8298 8311 := g8297
private theorem h69_71 : Mixed 8297 8311 := mixed_join (b:=8298) h69_70 h70_71
private theorem h68_71 : Mixed 8294 8311 := mixed_join (b:=8297) h68_69 h69_71
private theorem h65_71 : Mixed 8291 8311 := mixed_join (b:=8294) h65_68 h68_71
private theorem h59_71 : Mixed 8269 8311 := mixed_join (b:=8291) h59_65 h65_71
private theorem h47_71 : Mixed 8221 8311 := mixed_join (b:=8269) h47_59 h59_71
private theorem h71_72 : Mixed 8311 8312 := r8311
private theorem h72_73 : Mixed 8312 8317 := g8311
private theorem h73_74 : Mixed 8317 8318 := r8317
private theorem h72_74 : Mixed 8312 8318 := mixed_join (b:=8317) h72_73 h73_74
private theorem h71_74 : Mixed 8311 8318 := mixed_join (b:=8312) h71_72 h72_74
private theorem h74_75 : Mixed 8318 8329 := g8317
private theorem h75_76 : Mixed 8329 8330 := r8329
private theorem h76_77 : Mixed 8330 8353 := g8329
private theorem h75_77 : Mixed 8329 8353 := mixed_join (b:=8330) h75_76 h76_77
private theorem h74_77 : Mixed 8318 8353 := mixed_join (b:=8329) h74_75 h75_77
private theorem h71_77 : Mixed 8311 8353 := mixed_join (b:=8318) h71_74 h74_77
private theorem h77_78 : Mixed 8353 8354 := r8353
private theorem h78_79 : Mixed 8354 8363 := g8353
private theorem h79_80 : Mixed 8363 8364 := r8363
private theorem h78_80 : Mixed 8354 8364 := mixed_join (b:=8363) h78_79 h79_80
private theorem h77_80 : Mixed 8353 8364 := mixed_join (b:=8354) h77_78 h78_80
private theorem h80_81 : Mixed 8364 8369 := g8363
private theorem h81_82 : Mixed 8369 8370 := r8369
private theorem h82_83 : Mixed 8370 8377 := g8369
private theorem h81_83 : Mixed 8369 8377 := mixed_join (b:=8370) h81_82 h82_83
private theorem h80_83 : Mixed 8364 8377 := mixed_join (b:=8369) h80_81 h81_83
private theorem h77_83 : Mixed 8353 8377 := mixed_join (b:=8364) h77_80 h80_83
private theorem h71_83 : Mixed 8311 8377 := mixed_join (b:=8353) h71_77 h77_83
private theorem h83_84 : Mixed 8377 8378 := r8377
private theorem h84_85 : Mixed 8378 8387 := g8377
private theorem h85_86 : Mixed 8387 8388 := r8387
private theorem h84_86 : Mixed 8378 8388 := mixed_join (b:=8387) h84_85 h85_86
private theorem h83_86 : Mixed 8377 8388 := mixed_join (b:=8378) h83_84 h84_86
private theorem h86_87 : Mixed 8388 8389 := g8387
private theorem h87_88 : Mixed 8389 8390 := r8389
private theorem h88_89 : Mixed 8390 8419 := g8389
private theorem h87_89 : Mixed 8389 8419 := mixed_join (b:=8390) h87_88 h88_89
private theorem h86_89 : Mixed 8388 8419 := mixed_join (b:=8389) h86_87 h87_89
private theorem h83_89 : Mixed 8377 8419 := mixed_join (b:=8388) h83_86 h86_89
private theorem h89_90 : Mixed 8419 8420 := r8419
private theorem h90_91 : Mixed 8420 8423 := g8419
private theorem h91_92 : Mixed 8423 8424 := r8423
private theorem h90_92 : Mixed 8420 8424 := mixed_join (b:=8423) h90_91 h91_92
private theorem h89_92 : Mixed 8419 8424 := mixed_join (b:=8420) h89_90 h90_92
private theorem h92_93 : Mixed 8424 8429 := g8423
private theorem h93_94 : Mixed 8429 8430 := r8429
private theorem h94_95 : Mixed 8430 8431 := g8429
private theorem h93_95 : Mixed 8429 8431 := mixed_join (b:=8430) h93_94 h94_95
private theorem h92_95 : Mixed 8424 8431 := mixed_join (b:=8429) h92_93 h93_95
private theorem h89_95 : Mixed 8419 8431 := mixed_join (b:=8424) h89_92 h92_95
private theorem h83_95 : Mixed 8377 8431 := mixed_join (b:=8419) h83_89 h89_95
private theorem h71_95 : Mixed 8311 8431 := mixed_join (b:=8377) h71_83 h83_95
private theorem h47_95 : Mixed 8221 8431 := mixed_join (b:=8311) h47_71 h71_95
private theorem h0_95 : Mixed 8009 8431 := mixed_join (b:=8221) h0_47 h47_95
public theorem rows : Mixed 8009 8431 := h0_95
end ButheNumeric.Rect.RectGroup022
