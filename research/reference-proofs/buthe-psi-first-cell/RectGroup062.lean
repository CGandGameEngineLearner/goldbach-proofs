module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup062
private theorem s26459x0_1 : Sum (candidate 26459) 1 192 (-1119) := checked (by decide +kernel)
private theorem s26459x1_2 : Sum (candidate 26459) 193 62 721 := checked (by decide +kernel)
private theorem s26459x0_2 : Sum (candidate 26459) 1 254 (-398) := join (a:=1) (n:=192) (m:=62) (z:=(-1119)) (w:=721) s26459x0_1 s26459x1_2
private theorem p26459x0_1 : Sum (page 26459) 0 32 34853 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26459x1_2 : Sum (page 26459) 32 32 (-28055) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26459x0_2 : Sum (page 26459) 0 64 6798 := join (a:=0) (n:=32) (m:=32) (z:=34853) (w:=(-28055)) p26459x0_1 p26459x1_2
private theorem p26459x2_3 : Sum (page 26459) 64 32 (-35830) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26459x3_4 : Sum (page 26459) 96 32 25411 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26459x4_5 : Sum (page 26459) 128 17 (-7918) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26459x3_5 : Sum (page 26459) 96 49 17493 := join (a:=96) (n:=32) (m:=17) (z:=25411) (w:=(-7918)) p26459x3_4 p26459x4_5
private theorem p26459x2_5 : Sum (page 26459) 64 81 (-18337) := join (a:=64) (n:=32) (m:=49) (z:=(-35830)) (w:=17493) p26459x2_3 p26459x3_5
private theorem p26459x0_5 : Sum (page 26459) 0 145 (-11539) := join (a:=0) (n:=64) (m:=81) (z:=6798) (w:=(-18337)) p26459x0_2 p26459x2_5
private theorem r26459 : Mixed 26459 26460 := rect_one (certify (K:=254) (blocks:=145) (s:=(-398)) (t:=(-11539)) (by decide +kernel) s26459x0_2 p26459x0_5 (by decide +kernel))
private theorem g26459 : Mixed 26460 26479 := from_sparse (skip_interval (n:=19) (w:=0x81604018082e08338081204038080a20018085e04) (by decide +kernel))
private theorem s26479x0_1 : Sum (candidate 26479) 1 192 (-1101) := checked (by decide +kernel)
private theorem s26479x1_2 : Sum (candidate 26479) 193 62 723 := checked (by decide +kernel)
private theorem s26479x0_2 : Sum (candidate 26479) 1 254 (-378) := join (a:=1) (n:=192) (m:=62) (z:=(-1101)) (w:=723) s26479x0_1 s26479x1_2
private theorem p26479x0_1 : Sum (page 26479) 0 32 34790 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26479x1_2 : Sum (page 26479) 32 32 (-28042) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26479x0_2 : Sum (page 26479) 0 64 6748 := join (a:=0) (n:=32) (m:=32) (z:=34790) (w:=(-28042)) p26479x0_1 p26479x1_2
private theorem p26479x2_3 : Sum (page 26479) 64 32 (-35797) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26479x3_4 : Sum (page 26479) 96 32 25448 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26479x4_5 : Sum (page 26479) 128 17 (-7958) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26479x3_5 : Sum (page 26479) 96 49 17490 := join (a:=96) (n:=32) (m:=17) (z:=25448) (w:=(-7958)) p26479x3_4 p26479x4_5
private theorem p26479x2_5 : Sum (page 26479) 64 81 (-18307) := join (a:=64) (n:=32) (m:=49) (z:=(-35797)) (w:=17490) p26479x2_3 p26479x3_5
private theorem p26479x0_5 : Sum (page 26479) 0 145 (-11559) := join (a:=0) (n:=64) (m:=81) (z:=6748) (w:=(-18307)) p26479x0_2 p26479x2_5
private theorem r26479 : Mixed 26479 26480 := rect_one (certify (K:=254) (blocks:=145) (s:=(-378)) (t:=(-11559)) (by decide +kernel) s26479x0_2 p26479x0_5 (by decide +kernel))
private theorem g26479 : Mixed 26480 26489 := from_sparse (skip_interval (n:=9) (w:=0x8368080a04238080610) (by decide +kernel))
private theorem s26489x0_1 : Sum (candidate 26489) 1 192 (-1169) := checked (by decide +kernel)
private theorem s26489x1_2 : Sum (candidate 26489) 193 64 598 := checked (by decide +kernel)
private theorem s26489x0_2 : Sum (candidate 26489) 1 256 (-571) := join (a:=1) (n:=192) (m:=64) (z:=(-1169)) (w:=598) s26489x0_1 s26489x1_2
private theorem p26489x0_1 : Sum (page 26489) 0 32 34811 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26489x1_2 : Sum (page 26489) 32 32 (-27991) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26489x0_2 : Sum (page 26489) 0 64 6820 := join (a:=0) (n:=32) (m:=32) (z:=34811) (w:=(-27991)) p26489x0_1 p26489x1_2
private theorem p26489x2_3 : Sum (page 26489) 64 32 (-35746) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26489x3_4 : Sum (page 26489) 96 32 25423 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26489x4_5 : Sum (page 26489) 128 16 (-10517) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26489x3_5 : Sum (page 26489) 96 48 14906 := join (a:=96) (n:=32) (m:=16) (z:=25423) (w:=(-10517)) p26489x3_4 p26489x4_5
private theorem p26489x2_5 : Sum (page 26489) 64 80 (-20840) := join (a:=64) (n:=32) (m:=48) (z:=(-35746)) (w:=14906) p26489x2_3 p26489x3_5
private theorem p26489x0_5 : Sum (page 26489) 0 144 (-14020) := join (a:=0) (n:=64) (m:=80) (z:=6820) (w:=(-20840)) p26489x0_2 p26489x2_5
private theorem r26489 : Mixed 26489 26490 := rect_one (certify (K:=256) (blocks:=144) (s:=(-571)) (t:=(-14020)) (by decide +kernel) s26489x0_2 p26489x0_5 (by decide +kernel))
private theorem g26489 : Mixed 26490 26497 := from_sparse (skip_interval (n:=7) (w:=0x2000a02018107602) (by decide +kernel))
private theorem s26497x0_1 : Sum (candidate 26497) 1 192 (-1100) := checked (by decide +kernel)
private theorem s26497x1_2 : Sum (candidate 26497) 193 63 718 := checked (by decide +kernel)
private theorem s26497x0_2 : Sum (candidate 26497) 1 255 (-382) := join (a:=1) (n:=192) (m:=63) (z:=(-1100)) (w:=718) s26497x0_1 s26497x1_2
private theorem p26497x0_1 : Sum (page 26497) 0 32 34728 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26497x1_2 : Sum (page 26497) 32 32 (-28005) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26497x0_2 : Sum (page 26497) 0 64 6723 := join (a:=0) (n:=32) (m:=32) (z:=34728) (w:=(-28005)) p26497x0_1 p26497x1_2
private theorem p26497x2_3 : Sum (page 26497) 64 32 (-35739) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26497x3_4 : Sum (page 26497) 96 32 25381 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26497x4_5 : Sum (page 26497) 128 16 (-10517) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26497x3_5 : Sum (page 26497) 96 48 14864 := join (a:=96) (n:=32) (m:=16) (z:=25381) (w:=(-10517)) p26497x3_4 p26497x4_5
private theorem p26497x2_5 : Sum (page 26497) 64 80 (-20875) := join (a:=64) (n:=32) (m:=48) (z:=(-35739)) (w:=14864) p26497x2_3 p26497x3_5
private theorem p26497x0_5 : Sum (page 26497) 0 144 (-14152) := join (a:=0) (n:=64) (m:=80) (z:=6723) (w:=(-20875)) p26497x0_2 p26497x2_5
private theorem r26497 : Mixed 26497 26498 := rect_one (certify (K:=255) (blocks:=144) (s:=(-382)) (t:=(-14152)) (by decide +kernel) s26497x0_2 p26497x0_5 (by decide +kernel))
private theorem g26497 : Mixed 26498 26501 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s26501x0_1 : Sum (candidate 26501) 1 192 (-1107) := checked (by decide +kernel)
private theorem s26501x1_2 : Sum (candidate 26501) 193 63 738 := checked (by decide +kernel)
private theorem s26501x0_2 : Sum (candidate 26501) 1 255 (-369) := join (a:=1) (n:=192) (m:=63) (z:=(-1107)) (w:=738) s26501x0_1 s26501x1_2
private theorem p26501x0_1 : Sum (page 26501) 0 32 34819 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26501x1_2 : Sum (page 26501) 32 32 (-28000) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26501x0_2 : Sum (page 26501) 0 64 6819 := join (a:=0) (n:=32) (m:=32) (z:=34819) (w:=(-28000)) p26501x0_1 p26501x1_2
private theorem p26501x2_3 : Sum (page 26501) 64 32 (-35787) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26501x3_4 : Sum (page 26501) 96 32 25323 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26501x4_5 : Sum (page 26501) 128 16 (-10520) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26501x3_5 : Sum (page 26501) 96 48 14803 := join (a:=96) (n:=32) (m:=16) (z:=25323) (w:=(-10520)) p26501x3_4 p26501x4_5
private theorem p26501x2_5 : Sum (page 26501) 64 80 (-20984) := join (a:=64) (n:=32) (m:=48) (z:=(-35787)) (w:=14803) p26501x2_3 p26501x3_5
private theorem p26501x0_5 : Sum (page 26501) 0 144 (-14165) := join (a:=0) (n:=64) (m:=80) (z:=6819) (w:=(-20984)) p26501x0_2 p26501x2_5
private theorem r26501 : Mixed 26501 26502 := rect_one (certify (K:=255) (blocks:=144) (s:=(-369)) (t:=(-14165)) (by decide +kernel) s26501x0_2 p26501x0_5 (by decide +kernel))
private theorem g26501 : Mixed 26502 26513 := from_sparse (skip_interval (n:=11) (w:=0x400602188101a02048202202) (by decide +kernel))
private theorem s26513x0_1 : Sum (candidate 26513) 1 192 (-1029) := checked (by decide +kernel)
private theorem s26513x1_2 : Sum (candidate 26513) 193 63 783 := checked (by decide +kernel)
private theorem s26513x0_2 : Sum (candidate 26513) 1 255 (-246) := join (a:=1) (n:=192) (m:=63) (z:=(-1029)) (w:=783) s26513x0_1 s26513x1_2
private theorem p26513x0_1 : Sum (page 26513) 0 32 34687 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26513x1_2 : Sum (page 26513) 32 32 (-27966) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26513x0_2 : Sum (page 26513) 0 64 6721 := join (a:=0) (n:=32) (m:=32) (z:=34687) (w:=(-27966)) p26513x0_1 p26513x1_2
private theorem p26513x2_3 : Sum (page 26513) 64 32 (-35792) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26513x3_4 : Sum (page 26513) 96 32 25275 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26513x4_5 : Sum (page 26513) 128 16 (-10492) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26513x3_5 : Sum (page 26513) 96 48 14783 := join (a:=96) (n:=32) (m:=16) (z:=25275) (w:=(-10492)) p26513x3_4 p26513x4_5
private theorem p26513x2_5 : Sum (page 26513) 64 80 (-21009) := join (a:=64) (n:=32) (m:=48) (z:=(-35792)) (w:=14783) p26513x2_3 p26513x3_5
private theorem p26513x0_5 : Sum (page 26513) 0 144 (-14288) := join (a:=0) (n:=64) (m:=80) (z:=6721) (w:=(-21009)) p26513x0_2 p26513x2_5
private theorem r26513 : Mixed 26513 26514 := rect_one (certify (K:=255) (blocks:=144) (s:=(-246)) (t:=(-14288)) (by decide +kernel) s26513x0_2 p26513x0_5 (by decide +kernel))
private theorem g26513 : Mixed 26514 26539 := from_sparse (skip_interval (n:=25) (w:=0x20382006024e81056020188052020c8101202058202e02018100a02) (by decide +kernel))
private theorem s26539x0_1 : Sum (candidate 26539) 1 192 (-1375) := checked (by decide +kernel)
private theorem s26539x1_2 : Sum (candidate 26539) 193 63 803 := checked (by decide +kernel)
private theorem s26539x0_2 : Sum (candidate 26539) 1 255 (-572) := join (a:=1) (n:=192) (m:=63) (z:=(-1375)) (w:=803) s26539x0_1 s26539x1_2
private theorem p26539x0_1 : Sum (page 26539) 0 32 34717 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26539x1_2 : Sum (page 26539) 32 32 (-27861) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26539x0_2 : Sum (page 26539) 0 64 6856 := join (a:=0) (n:=32) (m:=32) (z:=34717) (w:=(-27861)) p26539x0_1 p26539x1_2
private theorem p26539x2_3 : Sum (page 26539) 64 32 (-35697) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26539x3_4 : Sum (page 26539) 96 32 25294 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26539x4_5 : Sum (page 26539) 128 16 (-10415) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26539x3_5 : Sum (page 26539) 96 48 14879 := join (a:=96) (n:=32) (m:=16) (z:=25294) (w:=(-10415)) p26539x3_4 p26539x4_5
private theorem p26539x2_5 : Sum (page 26539) 64 80 (-20818) := join (a:=64) (n:=32) (m:=48) (z:=(-35697)) (w:=14879) p26539x2_3 p26539x3_5
private theorem p26539x0_5 : Sum (page 26539) 0 144 (-13962) := join (a:=0) (n:=64) (m:=80) (z:=6856) (w:=(-20818)) p26539x0_2 p26539x2_5
private theorem r26539 : Mixed 26539 26540 := rect_one (certify (K:=255) (blocks:=144) (s:=(-572)) (t:=(-13962)) (by decide +kernel) s26539x0_2 p26539x0_5 (by decide +kernel))
private theorem g26539 : Mixed 26540 26557 := from_sparse (skip_interval (n:=17) (w:=0x4028080608038091604018080a10058083604) (by decide +kernel))
private theorem s26557x0_1 : Sum (candidate 26557) 1 192 (-1179) := checked (by decide +kernel)
private theorem s26557x1_2 : Sum (candidate 26557) 193 63 689 := checked (by decide +kernel)
private theorem s26557x0_2 : Sum (candidate 26557) 1 255 (-490) := join (a:=1) (n:=192) (m:=63) (z:=(-1179)) (w:=689) s26557x0_1 s26557x1_2
private theorem p26557x0_1 : Sum (page 26557) 0 32 34723 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26557x1_2 : Sum (page 26557) 32 32 (-28021) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26557x0_2 : Sum (page 26557) 0 64 6702 := join (a:=0) (n:=32) (m:=32) (z:=34723) (w:=(-28021)) p26557x0_1 p26557x1_2
private theorem p26557x2_3 : Sum (page 26557) 64 32 (-35696) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26557x3_4 : Sum (page 26557) 96 32 25379 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26557x4_5 : Sum (page 26557) 128 16 (-10429) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26557x3_5 : Sum (page 26557) 96 48 14950 := join (a:=96) (n:=32) (m:=16) (z:=25379) (w:=(-10429)) p26557x3_4 p26557x4_5
private theorem p26557x2_5 : Sum (page 26557) 64 80 (-20746) := join (a:=64) (n:=32) (m:=48) (z:=(-35696)) (w:=14950) p26557x2_3 p26557x3_5
private theorem p26557x0_5 : Sum (page 26557) 0 144 (-14044) := join (a:=0) (n:=64) (m:=80) (z:=6702) (w:=(-20746)) p26557x0_2 p26557x2_5
private theorem r26557 : Mixed 26557 26558 := rect_one (certify (K:=255) (blocks:=144) (s:=(-490)) (t:=(-14044)) (by decide +kernel) s26557x0_2 p26557x0_5 (by decide +kernel))
private theorem g26557 : Mixed 26558 26561 := from_sparse (skip_interval (n:=3) (w:=0x1001202) (by decide +kernel))
private theorem s26561x0_1 : Sum (candidate 26561) 1 192 (-1194) := checked (by decide +kernel)
private theorem s26561x1_2 : Sum (candidate 26561) 193 63 694 := checked (by decide +kernel)
private theorem s26561x0_2 : Sum (candidate 26561) 1 255 (-500) := join (a:=1) (n:=192) (m:=63) (z:=(-1194)) (w:=694) s26561x0_1 s26561x1_2
private theorem p26561x0_1 : Sum (page 26561) 0 32 34677 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26561x1_2 : Sum (page 26561) 32 32 (-27962) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26561x0_2 : Sum (page 26561) 0 64 6715 := join (a:=0) (n:=32) (m:=32) (z:=34677) (w:=(-27962)) p26561x0_1 p26561x1_2
private theorem p26561x2_3 : Sum (page 26561) 64 32 (-35712) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26561x3_4 : Sum (page 26561) 96 32 25385 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26561x4_5 : Sum (page 26561) 128 16 (-10422) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26561x3_5 : Sum (page 26561) 96 48 14963 := join (a:=96) (n:=32) (m:=16) (z:=25385) (w:=(-10422)) p26561x3_4 p26561x4_5
private theorem p26561x2_5 : Sum (page 26561) 64 80 (-20749) := join (a:=64) (n:=32) (m:=48) (z:=(-35712)) (w:=14963) p26561x2_3 p26561x3_5
private theorem p26561x0_5 : Sum (page 26561) 0 144 (-14034) := join (a:=0) (n:=64) (m:=80) (z:=6715) (w:=(-20749)) p26561x0_2 p26561x2_5
private theorem r26561 : Mixed 26561 26562 := rect_one (certify (K:=255) (blocks:=144) (s:=(-500)) (t:=(-14034)) (by decide +kernel) s26561x0_2 p26561x0_5 (by decide +kernel))
private theorem g26561 : Mixed 26562 26569 := from_sparse (skip_interval (n:=7) (w:=0x203e0201810ca02) (by decide +kernel))
private theorem s26569x0_1 : Sum (candidate 26569) 1 192 (-1160) := checked (by decide +kernel)
private theorem s26569x1_2 : Sum (candidate 26569) 193 63 699 := checked (by decide +kernel)
private theorem s26569x0_2 : Sum (candidate 26569) 1 255 (-461) := join (a:=1) (n:=192) (m:=63) (z:=(-1160)) (w:=699) s26569x0_1 s26569x1_2
private theorem p26569x0_1 : Sum (page 26569) 0 32 34620 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26569x1_2 : Sum (page 26569) 32 32 (-27947) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26569x0_2 : Sum (page 26569) 0 64 6673 := join (a:=0) (n:=32) (m:=32) (z:=34620) (w:=(-27947)) p26569x0_1 p26569x1_2
private theorem p26569x2_3 : Sum (page 26569) 64 32 (-35674) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26569x3_4 : Sum (page 26569) 96 32 25381 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26569x4_5 : Sum (page 26569) 128 16 (-10453) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26569x3_5 : Sum (page 26569) 96 48 14928 := join (a:=96) (n:=32) (m:=16) (z:=25381) (w:=(-10453)) p26569x3_4 p26569x4_5
private theorem p26569x2_5 : Sum (page 26569) 64 80 (-20746) := join (a:=64) (n:=32) (m:=48) (z:=(-35674)) (w:=14928) p26569x2_3 p26569x3_5
private theorem p26569x0_5 : Sum (page 26569) 0 144 (-14073) := join (a:=0) (n:=64) (m:=80) (z:=6673) (w:=(-20746)) p26569x0_2 p26569x2_5
private theorem r26569 : Mixed 26569 26570 := rect_one (certify (K:=255) (blocks:=144) (s:=(-461)) (t:=(-14073)) (by decide +kernel) s26569x0_2 p26569x0_5 (by decide +kernel))
private theorem g26569 : Mixed 26570 26573 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s26573x0_1 : Sum (candidate 26573) 1 192 (-1084) := checked (by decide +kernel)
private theorem s26573x1_2 : Sum (candidate 26573) 193 63 690 := checked (by decide +kernel)
private theorem s26573x0_2 : Sum (candidate 26573) 1 255 (-394) := join (a:=1) (n:=192) (m:=63) (z:=(-1084)) (w:=690) s26573x0_1 s26573x1_2
private theorem p26573x0_1 : Sum (page 26573) 0 32 34618 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26573x1_2 : Sum (page 26573) 32 32 (-27912) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26573x0_2 : Sum (page 26573) 0 64 6706 := join (a:=0) (n:=32) (m:=32) (z:=34618) (w:=(-27912)) p26573x0_1 p26573x1_2
private theorem p26573x2_3 : Sum (page 26573) 64 32 (-35707) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26573x3_4 : Sum (page 26573) 96 32 25344 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26573x4_5 : Sum (page 26573) 128 16 (-10483) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26573x3_5 : Sum (page 26573) 96 48 14861 := join (a:=96) (n:=32) (m:=16) (z:=25344) (w:=(-10483)) p26573x3_4 p26573x4_5
private theorem p26573x2_5 : Sum (page 26573) 64 80 (-20846) := join (a:=64) (n:=32) (m:=48) (z:=(-35707)) (w:=14861) p26573x2_3 p26573x3_5
private theorem p26573x0_5 : Sum (page 26573) 0 144 (-14140) := join (a:=0) (n:=64) (m:=80) (z:=6706) (w:=(-20846)) p26573x0_2 p26573x2_5
private theorem r26573 : Mixed 26573 26574 := rect_one (certify (K:=255) (blocks:=144) (s:=(-394)) (t:=(-14140)) (by decide +kernel) s26573x0_2 p26573x0_5 (by decide +kernel))
private theorem g26573 : Mixed 26574 26591 := from_sparse (skip_interval (n:=17) (w:=0x2018101602028200602098100e02048403202) (by decide +kernel))
private theorem s26591x0_1 : Sum (candidate 26591) 1 192 (-911) := checked (by decide +kernel)
private theorem s26591x1_2 : Sum (candidate 26591) 193 63 556 := checked (by decide +kernel)
private theorem s26591x0_2 : Sum (candidate 26591) 1 255 (-355) := join (a:=1) (n:=192) (m:=63) (z:=(-911)) (w:=556) s26591x0_1 s26591x1_2
private theorem p26591x0_1 : Sum (page 26591) 0 32 34611 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26591x1_2 : Sum (page 26591) 32 32 (-27889) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26591x0_2 : Sum (page 26591) 0 64 6722 := join (a:=0) (n:=32) (m:=32) (z:=34611) (w:=(-27889)) p26591x0_1 p26591x1_2
private theorem p26591x2_3 : Sum (page 26591) 64 32 (-35630) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26591x3_4 : Sum (page 26591) 96 32 25224 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26591x4_5 : Sum (page 26591) 128 16 (-10495) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26591x3_5 : Sum (page 26591) 96 48 14729 := join (a:=96) (n:=32) (m:=16) (z:=25224) (w:=(-10495)) p26591x3_4 p26591x4_5
private theorem p26591x2_5 : Sum (page 26591) 64 80 (-20901) := join (a:=64) (n:=32) (m:=48) (z:=(-35630)) (w:=14729) p26591x2_3 p26591x3_5
private theorem p26591x0_5 : Sum (page 26591) 0 144 (-14179) := join (a:=0) (n:=64) (m:=80) (z:=6722) (w:=(-20901)) p26591x0_2 p26591x2_5
private theorem r26591 : Mixed 26591 26592 := rect_one (certify (K:=255) (blocks:=144) (s:=(-355)) (t:=(-14179)) (by decide +kernel) s26591x0_2 p26591x0_5 (by decide +kernel))
private theorem g26591 : Mixed 26592 26597 := from_sparse (skip_interval (n:=5) (w:=0x40d8080e20) (by decide +kernel))
private theorem s26597x0_1 : Sum (candidate 26597) 1 192 (-956) := checked (by decide +kernel)
private theorem s26597x1_2 : Sum (candidate 26597) 193 62 652 := checked (by decide +kernel)
private theorem s26597x0_2 : Sum (candidate 26597) 1 254 (-304) := join (a:=1) (n:=192) (m:=62) (z:=(-956)) (w:=652) s26597x0_1 s26597x1_2
private theorem p26597x0_1 : Sum (page 26597) 0 32 34654 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26597x1_2 : Sum (page 26597) 32 32 (-27962) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26597x0_2 : Sum (page 26597) 0 64 6692 := join (a:=0) (n:=32) (m:=32) (z:=34654) (w:=(-27962)) p26597x0_1 p26597x1_2
private theorem p26597x2_3 : Sum (page 26597) 64 32 (-35576) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26597x3_4 : Sum (page 26597) 96 32 25183 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26597x4_5 : Sum (page 26597) 128 16 (-10472) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26597x3_5 : Sum (page 26597) 96 48 14711 := join (a:=96) (n:=32) (m:=16) (z:=25183) (w:=(-10472)) p26597x3_4 p26597x4_5
private theorem p26597x2_5 : Sum (page 26597) 64 80 (-20865) := join (a:=64) (n:=32) (m:=48) (z:=(-35576)) (w:=14711) p26597x2_3 p26597x3_5
private theorem p26597x0_5 : Sum (page 26597) 0 144 (-14173) := join (a:=0) (n:=64) (m:=80) (z:=6692) (w:=(-20865)) p26597x0_2 p26597x2_5
private theorem r26597 : Mixed 26597 26598 := rect_one (certify (K:=254) (blocks:=144) (s:=(-304)) (t:=(-14173)) (by decide +kernel) s26597x0_2 p26597x0_5 (by decide +kernel))
private theorem g26597 : Mixed 26598 26627 := from_sparse (skip_interval (n:=29) (w:=0x2018349e02038100602158200a02048101a02058400602028104a02018208602) (by decide +kernel))
private theorem s26627x0_1 : Sum (candidate 26627) 1 192 (-1236) := checked (by decide +kernel)
private theorem s26627x1_2 : Sum (candidate 26627) 193 62 819 := checked (by decide +kernel)
private theorem s26627x0_2 : Sum (candidate 26627) 1 254 (-417) := join (a:=1) (n:=192) (m:=62) (z:=(-1236)) (w:=819) s26627x0_1 s26627x1_2
private theorem p26627x0_1 : Sum (page 26627) 0 32 34615 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26627x1_2 : Sum (page 26627) 32 32 (-27946) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26627x0_2 : Sum (page 26627) 0 64 6669 := join (a:=0) (n:=32) (m:=32) (z:=34615) (w:=(-27946)) p26627x0_1 p26627x1_2
private theorem p26627x2_3 : Sum (page 26627) 64 32 (-35636) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26627x3_4 : Sum (page 26627) 96 32 25295 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26627x4_5 : Sum (page 26627) 128 16 (-10388) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26627x3_5 : Sum (page 26627) 96 48 14907 := join (a:=96) (n:=32) (m:=16) (z:=25295) (w:=(-10388)) p26627x3_4 p26627x4_5
private theorem p26627x2_5 : Sum (page 26627) 64 80 (-20729) := join (a:=64) (n:=32) (m:=48) (z:=(-35636)) (w:=14907) p26627x2_3 p26627x3_5
private theorem p26627x0_5 : Sum (page 26627) 0 144 (-14060) := join (a:=0) (n:=64) (m:=80) (z:=6669) (w:=(-20729)) p26627x0_2 p26627x2_5
private theorem r26627 : Mixed 26627 26628 := rect_one (certify (K:=254) (blocks:=144) (s:=(-417)) (t:=(-14060)) (by decide +kernel) s26627x0_2 p26627x0_5 (by decide +kernel))
private theorem g26627 : Mixed 26628 26633 := from_sparse (skip_interval (n:=5) (w:=0x8048083e04) (by decide +kernel))
private theorem s26633x0_1 : Sum (candidate 26633) 1 192 (-1325) := checked (by decide +kernel)
private theorem s26633x1_2 : Sum (candidate 26633) 193 62 762 := checked (by decide +kernel)
private theorem s26633x0_2 : Sum (candidate 26633) 1 254 (-563) := join (a:=1) (n:=192) (m:=62) (z:=(-1325)) (w:=762) s26633x0_1 s26633x1_2
private theorem p26633x0_1 : Sum (page 26633) 0 32 34550 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26633x1_2 : Sum (page 26633) 32 32 (-27808) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26633x0_2 : Sum (page 26633) 0 64 6742 := join (a:=0) (n:=32) (m:=32) (z:=34550) (w:=(-27808)) p26633x0_1 p26633x1_2
private theorem p26633x2_3 : Sum (page 26633) 64 32 (-35590) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26633x3_4 : Sum (page 26633) 96 32 25292 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26633x4_5 : Sum (page 26633) 128 16 (-10358) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26633x3_5 : Sum (page 26633) 96 48 14934 := join (a:=96) (n:=32) (m:=16) (z:=25292) (w:=(-10358)) p26633x3_4 p26633x4_5
private theorem p26633x2_5 : Sum (page 26633) 64 80 (-20656) := join (a:=64) (n:=32) (m:=48) (z:=(-35590)) (w:=14934) p26633x2_3 p26633x3_5
private theorem p26633x0_5 : Sum (page 26633) 0 144 (-13914) := join (a:=0) (n:=64) (m:=80) (z:=6742) (w:=(-20656)) p26633x0_2 p26633x2_5
private theorem r26633 : Mixed 26633 26634 := rect_one (certify (K:=254) (blocks:=144) (s:=(-563)) (t:=(-13914)) (by decide +kernel) s26633x0_2 p26633x0_5 (by decide +kernel))
private theorem g26633 : Mixed 26634 26641 := from_sparse (skip_interval (n:=7) (w:=0x402202018100a02) (by decide +kernel))
private theorem s26641x0_1 : Sum (candidate 26641) 1 192 (-1331) := checked (by decide +kernel)
private theorem s26641x1_2 : Sum (candidate 26641) 193 62 773 := checked (by decide +kernel)
private theorem s26641x0_2 : Sum (candidate 26641) 1 254 (-558) := join (a:=1) (n:=192) (m:=62) (z:=(-1331)) (w:=773) s26641x0_1 s26641x1_2
private theorem p26641x0_1 : Sum (page 26641) 0 32 34567 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26641x1_2 : Sum (page 26641) 32 32 (-27866) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26641x0_2 : Sum (page 26641) 0 64 6701 := join (a:=0) (n:=32) (m:=32) (z:=34567) (w:=(-27866)) p26641x0_1 p26641x1_2
private theorem p26641x2_3 : Sum (page 26641) 64 32 (-35572) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26641x3_4 : Sum (page 26641) 96 32 25327 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26641x4_5 : Sum (page 26641) 128 16 (-10375) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26641x3_5 : Sum (page 26641) 96 48 14952 := join (a:=96) (n:=32) (m:=16) (z:=25327) (w:=(-10375)) p26641x3_4 p26641x4_5
private theorem p26641x2_5 : Sum (page 26641) 64 80 (-20620) := join (a:=64) (n:=32) (m:=48) (z:=(-35572)) (w:=14952) p26641x2_3 p26641x3_5
private theorem p26641x0_5 : Sum (page 26641) 0 144 (-13919) := join (a:=0) (n:=64) (m:=80) (z:=6701) (w:=(-20620)) p26641x0_2 p26641x2_5
private theorem r26641 : Mixed 26641 26642 := rect_one (certify (K:=254) (blocks:=144) (s:=(-558)) (t:=(-13919)) (by decide +kernel) s26641x0_2 p26641x0_5 (by decide +kernel))
private theorem g26641 : Mixed 26642 26647 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s26647x0_1 : Sum (candidate 26647) 1 192 (-1276) := checked (by decide +kernel)
private theorem s26647x1_2 : Sum (candidate 26647) 193 62 777 := checked (by decide +kernel)
private theorem s26647x0_2 : Sum (candidate 26647) 1 254 (-499) := join (a:=1) (n:=192) (m:=62) (z:=(-1276)) (w:=777) s26647x0_1 s26647x1_2
private theorem p26647x0_1 : Sum (page 26647) 0 32 34500 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26647x1_2 : Sum (page 26647) 32 32 (-27851) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26647x0_2 : Sum (page 26647) 0 64 6649 := join (a:=0) (n:=32) (m:=32) (z:=34500) (w:=(-27851)) p26647x0_1 p26647x1_2
private theorem p26647x2_3 : Sum (page 26647) 64 32 (-35532) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26647x3_4 : Sum (page 26647) 96 32 25292 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26647x4_5 : Sum (page 26647) 128 16 (-10387) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26647x3_5 : Sum (page 26647) 96 48 14905 := join (a:=96) (n:=32) (m:=16) (z:=25292) (w:=(-10387)) p26647x3_4 p26647x4_5
private theorem p26647x2_5 : Sum (page 26647) 64 80 (-20627) := join (a:=64) (n:=32) (m:=48) (z:=(-35532)) (w:=14905) p26647x2_3 p26647x3_5
private theorem p26647x0_5 : Sum (page 26647) 0 144 (-13978) := join (a:=0) (n:=64) (m:=80) (z:=6649) (w:=(-20627)) p26647x0_2 p26647x2_5
private theorem r26647 : Mixed 26647 26648 := rect_one (certify (K:=254) (blocks:=144) (s:=(-499)) (t:=(-13978)) (by decide +kernel) s26647x0_2 p26647x0_5 (by decide +kernel))
private theorem g26647 : Mixed 26648 26669 := from_sparse (skip_interval (n:=21) (w:=0x4048080a080380806041a80826200180816040e808a208) (by decide +kernel))
private theorem s26669x0_1 : Sum (candidate 26669) 1 192 (-1113) := checked (by decide +kernel)
private theorem s26669x1_2 : Sum (candidate 26669) 193 62 719 := checked (by decide +kernel)
private theorem s26669x0_2 : Sum (candidate 26669) 1 254 (-394) := join (a:=1) (n:=192) (m:=62) (z:=(-1113)) (w:=719) s26669x0_1 s26669x1_2
private theorem p26669x0_1 : Sum (page 26669) 0 32 34550 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26669x1_2 : Sum (page 26669) 32 32 (-27863) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26669x0_2 : Sum (page 26669) 0 64 6687 := join (a:=0) (n:=32) (m:=32) (z:=34550) (w:=(-27863)) p26669x0_1 p26669x1_2
private theorem p26669x2_3 : Sum (page 26669) 64 32 (-35493) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26669x3_4 : Sum (page 26669) 96 32 25122 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26669x4_5 : Sum (page 26669) 128 16 (-10399) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26669x3_5 : Sum (page 26669) 96 48 14723 := join (a:=96) (n:=32) (m:=16) (z:=25122) (w:=(-10399)) p26669x3_4 p26669x4_5
private theorem p26669x2_5 : Sum (page 26669) 64 80 (-20770) := join (a:=64) (n:=32) (m:=48) (z:=(-35493)) (w:=14723) p26669x2_3 p26669x3_5
private theorem p26669x0_5 : Sum (page 26669) 0 144 (-14083) := join (a:=0) (n:=64) (m:=80) (z:=6687) (w:=(-20770)) p26669x0_2 p26669x2_5
private theorem r26669 : Mixed 26669 26670 := rect_one (certify (K:=254) (blocks:=144) (s:=(-394)) (t:=(-14083)) (by decide +kernel) s26669x0_2 p26669x0_5 (by decide +kernel))
private theorem g26669 : Mixed 26670 26681 := from_sparse (skip_interval (n:=11) (w:=0x200602038103202018412a02) (by decide +kernel))
private theorem s26681x0_1 : Sum (candidate 26681) 1 192 (-1095) := checked (by decide +kernel)
private theorem s26681x1_2 : Sum (candidate 26681) 193 62 725 := checked (by decide +kernel)
private theorem s26681x0_2 : Sum (candidate 26681) 1 254 (-370) := join (a:=1) (n:=192) (m:=62) (z:=(-1095)) (w:=725) s26681x0_1 s26681x1_2
private theorem p26681x0_1 : Sum (page 26681) 0 32 34539 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26681x1_2 : Sum (page 26681) 32 32 (-27853) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26681x0_2 : Sum (page 26681) 0 64 6686 := join (a:=0) (n:=32) (m:=32) (z:=34539) (w:=(-27853)) p26681x0_1 p26681x1_2
private theorem p26681x2_3 : Sum (page 26681) 64 32 (-35519) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26681x3_4 : Sum (page 26681) 96 32 25146 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26681x4_5 : Sum (page 26681) 128 16 (-10420) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26681x3_5 : Sum (page 26681) 96 48 14726 := join (a:=96) (n:=32) (m:=16) (z:=25146) (w:=(-10420)) p26681x3_4 p26681x4_5
private theorem p26681x2_5 : Sum (page 26681) 64 80 (-20793) := join (a:=64) (n:=32) (m:=48) (z:=(-35519)) (w:=14726) p26681x2_3 p26681x3_5
private theorem p26681x0_5 : Sum (page 26681) 0 144 (-14107) := join (a:=0) (n:=64) (m:=80) (z:=6686) (w:=(-20793)) p26681x0_2 p26681x2_5
private theorem r26681 : Mixed 26681 26682 := rect_one (certify (K:=254) (blocks:=144) (s:=(-370)) (t:=(-14107)) (by decide +kernel) s26681x0_2 p26681x0_5 (by decide +kernel))
private theorem g26681 : Mixed 26682 26683 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s26683x0_1 : Sum (candidate 26683) 1 192 (-1077) := checked (by decide +kernel)
private theorem s26683x1_2 : Sum (candidate 26683) 193 62 745 := checked (by decide +kernel)
private theorem s26683x0_2 : Sum (candidate 26683) 1 254 (-332) := join (a:=1) (n:=192) (m:=62) (z:=(-1077)) (w:=745) s26683x0_1 s26683x1_2
private theorem p26683x0_1 : Sum (page 26683) 0 32 34539 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26683x1_2 : Sum (page 26683) 32 32 (-27789) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26683x0_2 : Sum (page 26683) 0 64 6750 := join (a:=0) (n:=32) (m:=32) (z:=34539) (w:=(-27789)) p26683x0_1 p26683x1_2
private theorem p26683x2_3 : Sum (page 26683) 64 32 (-35557) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26683x3_4 : Sum (page 26683) 96 32 25094 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26683x4_5 : Sum (page 26683) 128 16 (-10432) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26683x3_5 : Sum (page 26683) 96 48 14662 := join (a:=96) (n:=32) (m:=16) (z:=25094) (w:=(-10432)) p26683x3_4 p26683x4_5
private theorem p26683x2_5 : Sum (page 26683) 64 80 (-20895) := join (a:=64) (n:=32) (m:=48) (z:=(-35557)) (w:=14662) p26683x2_3 p26683x3_5
private theorem p26683x0_5 : Sum (page 26683) 0 144 (-14145) := join (a:=0) (n:=64) (m:=80) (z:=6750) (w:=(-20895)) p26683x0_2 p26683x2_5
private theorem r26683 : Mixed 26683 26684 := rect_one (certify (K:=254) (blocks:=144) (s:=(-332)) (t:=(-14145)) (by decide +kernel) s26683x0_2 p26683x0_5 (by decide +kernel))
private theorem g26683 : Mixed 26684 26687 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s26687x0_1 : Sum (candidate 26687) 1 192 (-1029) := checked (by decide +kernel)
private theorem s26687x1_2 : Sum (candidate 26687) 193 62 705 := checked (by decide +kernel)
private theorem s26687x0_2 : Sum (candidate 26687) 1 254 (-324) := join (a:=1) (n:=192) (m:=62) (z:=(-1029)) (w:=705) s26687x0_1 s26687x1_2
private theorem p26687x0_1 : Sum (page 26687) 0 32 34501 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26687x1_2 : Sum (page 26687) 32 32 (-27763) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26687x0_2 : Sum (page 26687) 0 64 6738 := join (a:=0) (n:=32) (m:=32) (z:=34501) (w:=(-27763)) p26687x0_1 p26687x1_2
private theorem p26687x2_3 : Sum (page 26687) 64 32 (-35544) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26687x3_4 : Sum (page 26687) 96 32 25099 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26687x4_5 : Sum (page 26687) 128 16 (-10446) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26687x3_5 : Sum (page 26687) 96 48 14653 := join (a:=96) (n:=32) (m:=16) (z:=25099) (w:=(-10446)) p26687x3_4 p26687x4_5
private theorem p26687x2_5 : Sum (page 26687) 64 80 (-20891) := join (a:=64) (n:=32) (m:=48) (z:=(-35544)) (w:=14653) p26687x2_3 p26687x3_5
private theorem p26687x0_5 : Sum (page 26687) 0 144 (-14153) := join (a:=0) (n:=64) (m:=80) (z:=6738) (w:=(-20891)) p26687x0_2 p26687x2_5
private theorem r26687 : Mixed 26687 26688 := rect_one (certify (K:=254) (blocks:=144) (s:=(-324)) (t:=(-14153)) (by decide +kernel) s26687x0_2 p26687x0_5 (by decide +kernel))
private theorem g26687 : Mixed 26688 26693 := from_sparse (skip_interval (n:=5) (w:=0x4018081a40) (by decide +kernel))
private theorem s26693x0_1 : Sum (candidate 26693) 1 192 (-927) := checked (by decide +kernel)
private theorem s26693x1_2 : Sum (candidate 26693) 193 62 671 := checked (by decide +kernel)
private theorem s26693x0_2 : Sum (candidate 26693) 1 254 (-256) := join (a:=1) (n:=192) (m:=62) (z:=(-927)) (w:=671) s26693x0_1 s26693x1_2
private theorem p26693x0_1 : Sum (page 26693) 0 32 34499 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26693x1_2 : Sum (page 26693) 32 32 (-27859) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26693x0_2 : Sum (page 26693) 0 64 6640 := join (a:=0) (n:=32) (m:=32) (z:=34499) (w:=(-27859)) p26693x0_1 p26693x1_2
private theorem p26693x2_3 : Sum (page 26693) 64 32 (-35515) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26693x3_4 : Sum (page 26693) 96 32 25086 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26693x4_5 : Sum (page 26693) 128 16 (-10432) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26693x3_5 : Sum (page 26693) 96 48 14654 := join (a:=96) (n:=32) (m:=16) (z:=25086) (w:=(-10432)) p26693x3_4 p26693x4_5
private theorem p26693x2_5 : Sum (page 26693) 64 80 (-20861) := join (a:=64) (n:=32) (m:=48) (z:=(-35515)) (w:=14654) p26693x2_3 p26693x3_5
private theorem p26693x0_5 : Sum (page 26693) 0 144 (-14221) := join (a:=0) (n:=64) (m:=80) (z:=6640) (w:=(-20861)) p26693x0_2 p26693x2_5
private theorem r26693 : Mixed 26693 26694 := rect_one (certify (K:=254) (blocks:=144) (s:=(-256)) (t:=(-14221)) (by decide +kernel) s26693x0_2 p26693x0_5 (by decide +kernel))
private theorem g26693 : Mixed 26694 26699 := from_sparse (skip_interval (n:=5) (w:=0x2018200a02) (by decide +kernel))
private theorem s26699x0_1 : Sum (candidate 26699) 1 192 (-1048) := checked (by decide +kernel)
private theorem s26699x1_2 : Sum (candidate 26699) 193 62 627 := checked (by decide +kernel)
private theorem s26699x0_2 : Sum (candidate 26699) 1 254 (-421) := join (a:=1) (n:=192) (m:=62) (z:=(-1048)) (w:=627) s26699x0_1 s26699x1_2
private theorem p26699x0_1 : Sum (page 26699) 0 32 34549 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26699x1_2 : Sum (page 26699) 32 32 (-27876) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26699x0_2 : Sum (page 26699) 0 64 6673 := join (a:=0) (n:=32) (m:=32) (z:=34549) (w:=(-27876)) p26699x0_1 p26699x1_2
private theorem p26699x2_3 : Sum (page 26699) 64 32 (-35426) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26699x3_4 : Sum (page 26699) 96 32 25138 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26699x4_5 : Sum (page 26699) 128 16 (-10441) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26699x3_5 : Sum (page 26699) 96 48 14697 := join (a:=96) (n:=32) (m:=16) (z:=25138) (w:=(-10441)) p26699x3_4 p26699x4_5
private theorem p26699x2_5 : Sum (page 26699) 64 80 (-20729) := join (a:=64) (n:=32) (m:=48) (z:=(-35426)) (w:=14697) p26699x2_3 p26699x3_5
private theorem p26699x0_5 : Sum (page 26699) 0 144 (-14056) := join (a:=0) (n:=64) (m:=80) (z:=6673) (w:=(-20729)) p26699x0_2 p26699x2_5
private theorem r26699 : Mixed 26699 26700 := rect_one (certify (K:=254) (blocks:=144) (s:=(-421)) (t:=(-14056)) (by decide +kernel) s26699x0_2 p26699x0_5 (by decide +kernel))
private theorem g26699 : Mixed 26700 26701 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s26701x0_1 : Sum (candidate 26701) 1 192 (-1029) := checked (by decide +kernel)
private theorem s26701x1_2 : Sum (candidate 26701) 193 61 659 := checked (by decide +kernel)
private theorem s26701x0_2 : Sum (candidate 26701) 1 253 (-370) := join (a:=1) (n:=192) (m:=61) (z:=(-1029)) (w:=659) s26701x0_1 s26701x1_2
private theorem p26701x0_1 : Sum (page 26701) 0 32 34489 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26701x1_2 : Sum (page 26701) 32 32 (-27800) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26701x0_2 : Sum (page 26701) 0 64 6689 := join (a:=0) (n:=32) (m:=32) (z:=34489) (w:=(-27800)) p26701x0_1 p26701x1_2
private theorem p26701x2_3 : Sum (page 26701) 64 32 (-35479) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26701x3_4 : Sum (page 26701) 96 32 25163 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26701x4_5 : Sum (page 26701) 128 16 (-10423) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26701x3_5 : Sum (page 26701) 96 48 14740 := join (a:=96) (n:=32) (m:=16) (z:=25163) (w:=(-10423)) p26701x3_4 p26701x4_5
private theorem p26701x2_5 : Sum (page 26701) 64 80 (-20739) := join (a:=64) (n:=32) (m:=48) (z:=(-35479)) (w:=14740) p26701x2_3 p26701x3_5
private theorem p26701x0_5 : Sum (page 26701) 0 144 (-14050) := join (a:=0) (n:=64) (m:=80) (z:=6689) (w:=(-20739)) p26701x0_2 p26701x2_5
private theorem r26701 : Mixed 26701 26702 := rect_one (certify (K:=253) (blocks:=144) (s:=(-370)) (t:=(-14050)) (by decide +kernel) s26701x0_2 p26701x0_5 (by decide +kernel))
private theorem g26701 : Mixed 26702 26711 := from_sparse (skip_interval (n:=9) (w:=0x2018102202028403602) (by decide +kernel))
private theorem s26711x0_1 : Sum (candidate 26711) 1 192 (-1084) := checked (by decide +kernel)
private theorem s26711x1_2 : Sum (candidate 26711) 193 61 598 := checked (by decide +kernel)
private theorem s26711x0_2 : Sum (candidate 26711) 1 253 (-486) := join (a:=1) (n:=192) (m:=61) (z:=(-1084)) (w:=598) s26711x0_1 s26711x1_2
private theorem p26711x0_1 : Sum (page 26711) 0 32 34486 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26711x1_2 : Sum (page 26711) 32 32 (-27733) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26711x0_2 : Sum (page 26711) 0 64 6753 := join (a:=0) (n:=32) (m:=32) (z:=34486) (w:=(-27733)) p26711x0_1 p26711x1_2
private theorem p26711x2_3 : Sum (page 26711) 64 32 (-35478) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26711x3_4 : Sum (page 26711) 96 32 25200 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26711x4_5 : Sum (page 26711) 128 16 (-10409) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26711x3_5 : Sum (page 26711) 96 48 14791 := join (a:=96) (n:=32) (m:=16) (z:=25200) (w:=(-10409)) p26711x3_4 p26711x4_5
private theorem p26711x2_5 : Sum (page 26711) 64 80 (-20687) := join (a:=64) (n:=32) (m:=48) (z:=(-35478)) (w:=14791) p26711x2_3 p26711x3_5
private theorem p26711x0_5 : Sum (page 26711) 0 144 (-13934) := join (a:=0) (n:=64) (m:=80) (z:=6753) (w:=(-20687)) p26711x0_2 p26711x2_5
private theorem r26711 : Mixed 26711 26712 := rect_one (certify (K:=253) (blocks:=144) (s:=(-486)) (t:=(-13934)) (by decide +kernel) s26711x0_2 p26711x0_5 (by decide +kernel))
private theorem g26711 : Mixed 26712 26713 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s26713x0_1 : Sum (candidate 26713) 1 192 (-1097) := checked (by decide +kernel)
private theorem s26713x1_2 : Sum (candidate 26713) 193 61 585 := checked (by decide +kernel)
private theorem s26713x0_2 : Sum (candidate 26713) 1 253 (-512) := join (a:=1) (n:=192) (m:=61) (z:=(-1097)) (w:=585) s26713x0_1 s26713x1_2
private theorem p26713x0_1 : Sum (page 26713) 0 32 34438 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26713x1_2 : Sum (page 26713) 32 32 (-27712) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26713x0_2 : Sum (page 26713) 0 64 6726 := join (a:=0) (n:=32) (m:=32) (z:=34438) (w:=(-27712)) p26713x0_1 p26713x1_2
private theorem p26713x2_3 : Sum (page 26713) 64 32 (-35457) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26713x3_4 : Sum (page 26713) 96 32 25204 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26713x4_5 : Sum (page 26713) 128 16 (-10381) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26713x3_5 : Sum (page 26713) 96 48 14823 := join (a:=96) (n:=32) (m:=16) (z:=25204) (w:=(-10381)) p26713x3_4 p26713x4_5
private theorem p26713x2_5 : Sum (page 26713) 64 80 (-20634) := join (a:=64) (n:=32) (m:=48) (z:=(-35457)) (w:=14823) p26713x2_3 p26713x3_5
private theorem p26713x0_5 : Sum (page 26713) 0 144 (-13908) := join (a:=0) (n:=64) (m:=80) (z:=6726) (w:=(-20634)) p26713x0_2 p26713x2_5
private theorem r26713 : Mixed 26713 26714 := rect_one (certify (K:=253) (blocks:=144) (s:=(-512)) (t:=(-13908)) (by decide +kernel) s26713x0_2 p26713x0_5 (by decide +kernel))
private theorem g26713 : Mixed 26714 26717 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s26717x0_1 : Sum (candidate 26717) 1 192 (-1096) := checked (by decide +kernel)
private theorem s26717x1_2 : Sum (candidate 26717) 193 61 606 := checked (by decide +kernel)
private theorem s26717x0_2 : Sum (candidate 26717) 1 253 (-490) := join (a:=1) (n:=192) (m:=61) (z:=(-1096)) (w:=606) s26717x0_1 s26717x1_2
private theorem p26717x0_1 : Sum (page 26717) 0 32 34502 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26717x1_2 : Sum (page 26717) 32 32 (-27791) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26717x0_2 : Sum (page 26717) 0 64 6711 := join (a:=0) (n:=32) (m:=32) (z:=34502) (w:=(-27791)) p26717x0_1 p26717x1_2
private theorem p26717x2_3 : Sum (page 26717) 64 32 (-35489) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26717x3_4 : Sum (page 26717) 96 32 25216 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26717x4_5 : Sum (page 26717) 128 16 (-10368) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26717x3_5 : Sum (page 26717) 96 48 14848 := join (a:=96) (n:=32) (m:=16) (z:=25216) (w:=(-10368)) p26717x3_4 p26717x4_5
private theorem p26717x2_5 : Sum (page 26717) 64 80 (-20641) := join (a:=64) (n:=32) (m:=48) (z:=(-35489)) (w:=14848) p26717x2_3 p26717x3_5
private theorem p26717x0_5 : Sum (page 26717) 0 144 (-13930) := join (a:=0) (n:=64) (m:=80) (z:=6711) (w:=(-20641)) p26717x0_2 p26717x2_5
private theorem r26717 : Mixed 26717 26718 := rect_one (certify (K:=253) (blocks:=144) (s:=(-490)) (t:=(-13930)) (by decide +kernel) s26717x0_2 p26717x0_5 (by decide +kernel))
private theorem g26717 : Mixed 26718 26723 := from_sparse (skip_interval (n:=5) (w:=0x2048800e02) (by decide +kernel))
private theorem s26723x0_1 : Sum (candidate 26723) 1 192 (-1078) := checked (by decide +kernel)
private theorem s26723x1_2 : Sum (candidate 26723) 193 61 616 := checked (by decide +kernel)
private theorem s26723x0_2 : Sum (candidate 26723) 1 253 (-462) := join (a:=1) (n:=192) (m:=61) (z:=(-1078)) (w:=616) s26723x0_1 s26723x1_2
private theorem p26723x0_1 : Sum (page 26723) 0 32 34448 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26723x1_2 : Sum (page 26723) 32 32 (-27805) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26723x0_2 : Sum (page 26723) 0 64 6643 := join (a:=0) (n:=32) (m:=32) (z:=34448) (w:=(-27805)) p26723x0_1 p26723x1_2
private theorem p26723x2_3 : Sum (page 26723) 64 32 (-35467) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26723x3_4 : Sum (page 26723) 96 32 25221 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26723x4_5 : Sum (page 26723) 128 16 (-10355) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26723x3_5 : Sum (page 26723) 96 48 14866 := join (a:=96) (n:=32) (m:=16) (z:=25221) (w:=(-10355)) p26723x3_4 p26723x4_5
private theorem p26723x2_5 : Sum (page 26723) 64 80 (-20601) := join (a:=64) (n:=32) (m:=48) (z:=(-35467)) (w:=14866) p26723x2_3 p26723x3_5
private theorem p26723x0_5 : Sum (page 26723) 0 144 (-13958) := join (a:=0) (n:=64) (m:=80) (z:=6643) (w:=(-20601)) p26723x0_2 p26723x2_5
private theorem r26723 : Mixed 26723 26724 := rect_one (certify (K:=253) (blocks:=144) (s:=(-462)) (t:=(-13958)) (by decide +kernel) s26723x0_2 p26723x0_5 (by decide +kernel))
private theorem g26723 : Mixed 26724 26729 := from_sparse (skip_interval (n:=5) (w:=0x8018083204) (by decide +kernel))
private theorem s26729x0_1 : Sum (candidate 26729) 1 192 (-1222) := checked (by decide +kernel)
private theorem s26729x1_2 : Sum (candidate 26729) 193 61 714 := checked (by decide +kernel)
private theorem s26729x0_2 : Sum (candidate 26729) 1 253 (-508) := join (a:=1) (n:=192) (m:=61) (z:=(-1222)) (w:=714) s26729x0_1 s26729x1_2
private theorem p26729x0_1 : Sum (page 26729) 0 32 34467 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26729x1_2 : Sum (page 26729) 32 32 (-27813) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26729x0_2 : Sum (page 26729) 0 64 6654 := join (a:=0) (n:=32) (m:=32) (z:=34467) (w:=(-27813)) p26729x0_1 p26729x1_2
private theorem p26729x2_3 : Sum (page 26729) 64 32 (-35422) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26729x3_4 : Sum (page 26729) 96 32 25206 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26729x4_5 : Sum (page 26729) 128 16 (-10350) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26729x3_5 : Sum (page 26729) 96 48 14856 := join (a:=96) (n:=32) (m:=16) (z:=25206) (w:=(-10350)) p26729x3_4 p26729x4_5
private theorem p26729x2_5 : Sum (page 26729) 64 80 (-20566) := join (a:=64) (n:=32) (m:=48) (z:=(-35422)) (w:=14856) p26729x2_3 p26729x3_5
private theorem p26729x0_5 : Sum (page 26729) 0 144 (-13912) := join (a:=0) (n:=64) (m:=80) (z:=6654) (w:=(-20566)) p26729x0_2 p26729x2_5
private theorem r26729 : Mixed 26729 26730 := rect_one (certify (K:=253) (blocks:=144) (s:=(-508)) (t:=(-13912)) (by decide +kernel) s26729x0_2 p26729x0_5 (by decide +kernel))
private theorem g26729 : Mixed 26730 26731 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s26731x0_1 : Sum (candidate 26731) 1 192 (-1241) := checked (by decide +kernel)
private theorem s26731x1_2 : Sum (candidate 26731) 193 61 731 := checked (by decide +kernel)
private theorem s26731x0_2 : Sum (candidate 26731) 1 253 (-510) := join (a:=1) (n:=192) (m:=61) (z:=(-1241)) (w:=731) s26731x0_1 s26731x1_2
private theorem p26731x0_1 : Sum (page 26731) 0 32 34498 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26731x1_2 : Sum (page 26731) 32 32 (-27832) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26731x0_2 : Sum (page 26731) 0 64 6666 := join (a:=0) (n:=32) (m:=32) (z:=34498) (w:=(-27832)) p26731x0_1 p26731x1_2
private theorem p26731x2_3 : Sum (page 26731) 64 32 (-35409) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26731x3_4 : Sum (page 26731) 96 32 25187 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26731x4_5 : Sum (page 26731) 128 16 (-10354) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26731x3_5 : Sum (page 26731) 96 48 14833 := join (a:=96) (n:=32) (m:=16) (z:=25187) (w:=(-10354)) p26731x3_4 p26731x4_5
private theorem p26731x2_5 : Sum (page 26731) 64 80 (-20576) := join (a:=64) (n:=32) (m:=48) (z:=(-35409)) (w:=14833) p26731x2_3 p26731x3_5
private theorem p26731x0_5 : Sum (page 26731) 0 144 (-13910) := join (a:=0) (n:=64) (m:=80) (z:=6666) (w:=(-20576)) p26731x0_2 p26731x2_5
private theorem r26731 : Mixed 26731 26732 := rect_one (certify (K:=253) (blocks:=144) (s:=(-510)) (t:=(-13910)) (by decide +kernel) s26731x0_2 p26731x0_5 (by decide +kernel))
private theorem g26731 : Mixed 26732 26737 := from_sparse (skip_interval (n:=5) (w:=0x10028080604) (by decide +kernel))
private theorem s26737x0_1 : Sum (candidate 26737) 1 192 (-1210) := checked (by decide +kernel)
private theorem s26737x1_2 : Sum (candidate 26737) 193 61 769 := checked (by decide +kernel)
private theorem s26737x0_2 : Sum (candidate 26737) 1 253 (-441) := join (a:=1) (n:=192) (m:=61) (z:=(-1210)) (w:=769) s26737x0_1 s26737x1_2
private theorem p26737x0_1 : Sum (page 26737) 0 32 34421 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26737x1_2 : Sum (page 26737) 32 32 (-27739) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26737x0_2 : Sum (page 26737) 0 64 6682 := join (a:=0) (n:=32) (m:=32) (z:=34421) (w:=(-27739)) p26737x0_1 p26737x1_2
private theorem p26737x2_3 : Sum (page 26737) 64 32 (-35454) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26737x3_4 : Sum (page 26737) 96 32 25138 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26737x4_5 : Sum (page 26737) 128 16 (-10345) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26737x3_5 : Sum (page 26737) 96 48 14793 := join (a:=96) (n:=32) (m:=16) (z:=25138) (w:=(-10345)) p26737x3_4 p26737x4_5
private theorem p26737x2_5 : Sum (page 26737) 64 80 (-20661) := join (a:=64) (n:=32) (m:=48) (z:=(-35454)) (w:=14793) p26737x2_3 p26737x3_5
private theorem p26737x0_5 : Sum (page 26737) 0 144 (-13979) := join (a:=0) (n:=64) (m:=80) (z:=6682) (w:=(-20661)) p26737x0_2 p26737x2_5
private theorem r26737 : Mixed 26737 26738 := rect_one (certify (K:=253) (blocks:=144) (s:=(-441)) (t:=(-13979)) (by decide +kernel) s26737x0_2 p26737x0_5 (by decide +kernel))
private theorem g26737 : Mixed 26738 26759 := from_sparse (skip_interval (n:=21) (w:=0x20d8100a020fa0006020b8100e02018205e023c8101202) (by decide +kernel))
private theorem s26759x0_1 : Sum (candidate 26759) 1 192 (-1137) := checked (by decide +kernel)
private theorem s26759x1_2 : Sum (candidate 26759) 193 61 752 := checked (by decide +kernel)
private theorem s26759x0_2 : Sum (candidate 26759) 1 253 (-385) := join (a:=1) (n:=192) (m:=61) (z:=(-1137)) (w:=752) s26759x0_1 s26759x1_2
private theorem p26759x0_1 : Sum (page 26759) 0 32 34364 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26759x1_2 : Sum (page 26759) 32 32 (-27758) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26759x0_2 : Sum (page 26759) 0 64 6606 := join (a:=0) (n:=32) (m:=32) (z:=34364) (w:=(-27758)) p26759x0_1 p26759x1_2
private theorem p26759x2_3 : Sum (page 26759) 64 32 (-35395) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26759x3_4 : Sum (page 26759) 96 32 25107 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26759x4_5 : Sum (page 26759) 128 16 (-10353) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26759x3_5 : Sum (page 26759) 96 48 14754 := join (a:=96) (n:=32) (m:=16) (z:=25107) (w:=(-10353)) p26759x3_4 p26759x4_5
private theorem p26759x2_5 : Sum (page 26759) 64 80 (-20641) := join (a:=64) (n:=32) (m:=48) (z:=(-35395)) (w:=14754) p26759x2_3 p26759x3_5
private theorem p26759x0_5 : Sum (page 26759) 0 144 (-14035) := join (a:=0) (n:=64) (m:=80) (z:=6606) (w:=(-20641)) p26759x0_2 p26759x2_5
private theorem r26759 : Mixed 26759 26760 := rect_one (certify (K:=253) (blocks:=144) (s:=(-385)) (t:=(-14035)) (by decide +kernel) s26759x0_2 p26759x0_5 (by decide +kernel))
private theorem g26759 : Mixed 26760 26777 := from_sparse (skip_interval (n:=17) (w:=0x8048085204098080610068080a04018080e08) (by decide +kernel))
private theorem s26777x0_1 : Sum (candidate 26777) 1 192 (-1064) := checked (by decide +kernel)
private theorem s26777x1_2 : Sum (candidate 26777) 193 61 699 := checked (by decide +kernel)
private theorem s26777x0_2 : Sum (candidate 26777) 1 253 (-365) := join (a:=1) (n:=192) (m:=61) (z:=(-1064)) (w:=699) s26777x0_1 s26777x1_2
private theorem p26777x0_1 : Sum (page 26777) 0 32 34321 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26777x1_2 : Sum (page 26777) 32 32 (-27660) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26777x0_2 : Sum (page 26777) 0 64 6661 := join (a:=0) (n:=32) (m:=32) (z:=34321) (w:=(-27660)) p26777x0_1 p26777x1_2
private theorem p26777x2_3 : Sum (page 26777) 64 32 (-35407) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26777x3_4 : Sum (page 26777) 96 32 25049 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26777x4_5 : Sum (page 26777) 128 16 (-10358) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26777x3_5 : Sum (page 26777) 96 48 14691 := join (a:=96) (n:=32) (m:=16) (z:=25049) (w:=(-10358)) p26777x3_4 p26777x4_5
private theorem p26777x2_5 : Sum (page 26777) 64 80 (-20716) := join (a:=64) (n:=32) (m:=48) (z:=(-35407)) (w:=14691) p26777x2_3 p26777x3_5
private theorem p26777x0_5 : Sum (page 26777) 0 144 (-14055) := join (a:=0) (n:=64) (m:=80) (z:=6661) (w:=(-20716)) p26777x0_2 p26777x2_5
private theorem r26777 : Mixed 26777 26778 := rect_one (certify (K:=253) (blocks:=144) (s:=(-365)) (t:=(-14055)) (by decide +kernel) s26777x0_2 p26777x0_5 (by decide +kernel))
private theorem g26777 : Mixed 26778 26783 := from_sparse (skip_interval (n:=5) (w:=0x2018107a02) (by decide +kernel))
private theorem s26783x0_1 : Sum (candidate 26783) 1 192 (-1086) := checked (by decide +kernel)
private theorem s26783x1_2 : Sum (candidate 26783) 193 61 700 := checked (by decide +kernel)
private theorem s26783x0_2 : Sum (candidate 26783) 1 253 (-386) := join (a:=1) (n:=192) (m:=61) (z:=(-1086)) (w:=700) s26783x0_1 s26783x1_2
private theorem p26783x0_1 : Sum (page 26783) 0 32 34433 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26783x1_2 : Sum (page 26783) 32 32 (-27743) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26783x0_2 : Sum (page 26783) 0 64 6690 := join (a:=0) (n:=32) (m:=32) (z:=34433) (w:=(-27743)) p26783x0_1 p26783x1_2
private theorem p26783x2_3 : Sum (page 26783) 64 32 (-35386) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26783x3_4 : Sum (page 26783) 96 32 25048 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26783x4_5 : Sum (page 26783) 128 16 (-10386) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26783x3_5 : Sum (page 26783) 96 48 14662 := join (a:=96) (n:=32) (m:=16) (z:=25048) (w:=(-10386)) p26783x3_4 p26783x4_5
private theorem p26783x2_5 : Sum (page 26783) 64 80 (-20724) := join (a:=64) (n:=32) (m:=48) (z:=(-35386)) (w:=14662) p26783x2_3 p26783x3_5
private theorem p26783x0_5 : Sum (page 26783) 0 144 (-14034) := join (a:=0) (n:=64) (m:=80) (z:=6690) (w:=(-20724)) p26783x0_2 p26783x2_5
private theorem r26783 : Mixed 26783 26784 := rect_one (certify (K:=253) (blocks:=144) (s:=(-386)) (t:=(-14034)) (by decide +kernel) s26783x0_2 p26783x0_5 (by decide +kernel))
private theorem g26783 : Mixed 26784 26801 := from_sparse (skip_interval (n:=17) (w:=0x1001808fe04028081208248080e04018080a20) (by decide +kernel))
private theorem s26801x0_1 : Sum (candidate 26801) 1 192 (-1183) := checked (by decide +kernel)
private theorem s26801x1_2 : Sum (candidate 26801) 193 61 705 := checked (by decide +kernel)
private theorem s26801x0_2 : Sum (candidate 26801) 1 253 (-478) := join (a:=1) (n:=192) (m:=61) (z:=(-1183)) (w:=705) s26801x0_1 s26801x1_2
private theorem p26801x0_1 : Sum (page 26801) 0 32 34364 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26801x1_2 : Sum (page 26801) 32 32 (-27684) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26801x0_2 : Sum (page 26801) 0 64 6680 := join (a:=0) (n:=32) (m:=32) (z:=34364) (w:=(-27684)) p26801x0_1 p26801x1_2
private theorem p26801x2_3 : Sum (page 26801) 64 32 (-35345) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26801x3_4 : Sum (page 26801) 96 32 25121 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26801x4_5 : Sum (page 26801) 128 16 (-10398) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26801x3_5 : Sum (page 26801) 96 48 14723 := join (a:=96) (n:=32) (m:=16) (z:=25121) (w:=(-10398)) p26801x3_4 p26801x4_5
private theorem p26801x2_5 : Sum (page 26801) 64 80 (-20622) := join (a:=64) (n:=32) (m:=48) (z:=(-35345)) (w:=14723) p26801x2_3 p26801x3_5
private theorem p26801x0_5 : Sum (page 26801) 0 144 (-13942) := join (a:=0) (n:=64) (m:=80) (z:=6680) (w:=(-20622)) p26801x0_2 p26801x2_5
private theorem r26801 : Mixed 26801 26802 := rect_one (certify (K:=253) (blocks:=144) (s:=(-478)) (t:=(-13942)) (by decide +kernel) s26801x0_2 p26801x0_5 (by decide +kernel))
private theorem g26801 : Mixed 26802 26813 := from_sparse (skip_interval (n:=11) (w:=0x10a202088201602018106202) (by decide +kernel))
private theorem s26813x0_1 : Sum (candidate 26813) 1 192 (-1084) := checked (by decide +kernel)
private theorem s26813x1_2 : Sum (candidate 26813) 193 60 655 := checked (by decide +kernel)
private theorem s26813x0_2 : Sum (candidate 26813) 1 252 (-429) := join (a:=1) (n:=192) (m:=60) (z:=(-1084)) (w:=655) s26813x0_1 s26813x1_2
private theorem p26813x0_1 : Sum (page 26813) 0 32 34338 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26813x1_2 : Sum (page 26813) 32 32 (-27667) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26813x0_2 : Sum (page 26813) 0 64 6671 := join (a:=0) (n:=32) (m:=32) (z:=34338) (w:=(-27667)) p26813x0_1 p26813x1_2
private theorem p26813x2_3 : Sum (page 26813) 64 32 (-35316) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26813x3_4 : Sum (page 26813) 96 32 25074 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26813x4_5 : Sum (page 26813) 128 16 (-10363) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26813x3_5 : Sum (page 26813) 96 48 14711 := join (a:=96) (n:=32) (m:=16) (z:=25074) (w:=(-10363)) p26813x3_4 p26813x4_5
private theorem p26813x2_5 : Sum (page 26813) 64 80 (-20605) := join (a:=64) (n:=32) (m:=48) (z:=(-35316)) (w:=14711) p26813x2_3 p26813x3_5
private theorem p26813x0_5 : Sum (page 26813) 0 144 (-13934) := join (a:=0) (n:=64) (m:=80) (z:=6671) (w:=(-20605)) p26813x0_2 p26813x2_5
private theorem r26813 : Mixed 26813 26814 := rect_one (certify (K:=252) (blocks:=144) (s:=(-429)) (t:=(-13934)) (by decide +kernel) s26813x0_2 p26813x0_5 (by decide +kernel))
private theorem g26813 : Mixed 26814 26821 := from_sparse (skip_interval (n:=7) (w:=0x101a02019000a02) (by decide +kernel))
private theorem s26821x0_1 : Sum (candidate 26821) 1 192 (-1159) := checked (by decide +kernel)
private theorem s26821x1_2 : Sum (candidate 26821) 193 60 634 := checked (by decide +kernel)
private theorem s26821x0_2 : Sum (candidate 26821) 1 252 (-525) := join (a:=1) (n:=192) (m:=60) (z:=(-1159)) (w:=634) s26821x0_1 s26821x1_2
private theorem p26821x0_1 : Sum (page 26821) 0 32 34351 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26821x1_2 : Sum (page 26821) 32 32 (-27660) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26821x0_2 : Sum (page 26821) 0 64 6691 := join (a:=0) (n:=32) (m:=32) (z:=34351) (w:=(-27660)) p26821x0_1 p26821x1_2
private theorem p26821x2_3 : Sum (page 26821) 64 32 (-35304) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26821x3_4 : Sum (page 26821) 96 32 25067 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26821x4_5 : Sum (page 26821) 128 16 (-10292) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26821x3_5 : Sum (page 26821) 96 48 14775 := join (a:=96) (n:=32) (m:=16) (z:=25067) (w:=(-10292)) p26821x3_4 p26821x4_5
private theorem p26821x2_5 : Sum (page 26821) 64 80 (-20529) := join (a:=64) (n:=32) (m:=48) (z:=(-35304)) (w:=14775) p26821x2_3 p26821x3_5
private theorem p26821x0_5 : Sum (page 26821) 0 144 (-13838) := join (a:=0) (n:=64) (m:=80) (z:=6691) (w:=(-20529)) p26821x0_2 p26821x2_5
private theorem r26821 : Mixed 26821 26822 := rect_one (certify (K:=252) (blocks:=144) (s:=(-525)) (t:=(-13838)) (by decide +kernel) s26821x0_2 p26821x0_5 (by decide +kernel))
private theorem g26821 : Mixed 26822 26833 := from_sparse (skip_interval (n:=11) (w:=0x400e020481116020c8200602) (by decide +kernel))
private theorem s26833x0_1 : Sum (candidate 26833) 1 192 (-1041) := checked (by decide +kernel)
private theorem s26833x1_2 : Sum (candidate 26833) 193 60 554 := checked (by decide +kernel)
private theorem s26833x0_2 : Sum (candidate 26833) 1 252 (-487) := join (a:=1) (n:=192) (m:=60) (z:=(-1041)) (w:=554) s26833x0_1 s26833x1_2
private theorem p26833x0_1 : Sum (page 26833) 0 32 34388 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26833x1_2 : Sum (page 26833) 32 32 (-27698) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26833x0_2 : Sum (page 26833) 0 64 6690 := join (a:=0) (n:=32) (m:=32) (z:=34388) (w:=(-27698)) p26833x0_1 p26833x1_2
private theorem p26833x2_3 : Sum (page 26833) 64 32 (-35282) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26833x3_4 : Sum (page 26833) 96 32 25049 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26833x4_5 : Sum (page 26833) 128 16 (-10333) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26833x3_5 : Sum (page 26833) 96 48 14716 := join (a:=96) (n:=32) (m:=16) (z:=25049) (w:=(-10333)) p26833x3_4 p26833x4_5
private theorem p26833x2_5 : Sum (page 26833) 64 80 (-20566) := join (a:=64) (n:=32) (m:=48) (z:=(-35282)) (w:=14716) p26833x2_3 p26833x3_5
private theorem p26833x0_5 : Sum (page 26833) 0 144 (-13876) := join (a:=0) (n:=64) (m:=80) (z:=6690) (w:=(-20566)) p26833x0_2 p26833x2_5
private theorem r26833 : Mixed 26833 26834 := rect_one (certify (K:=252) (blocks:=144) (s:=(-487)) (t:=(-13876)) (by decide +kernel) s26833x0_2 p26833x0_5 (by decide +kernel))
private theorem g26833 : Mixed 26834 26839 := from_sparse (skip_interval (n:=5) (w:=0x2178100602) (by decide +kernel))
private theorem s26839x0_1 : Sum (candidate 26839) 1 192 (-1005) := checked (by decide +kernel)
private theorem s26839x1_2 : Sum (candidate 26839) 193 60 624 := checked (by decide +kernel)
private theorem s26839x0_2 : Sum (candidate 26839) 1 252 (-381) := join (a:=1) (n:=192) (m:=60) (z:=(-1005)) (w:=624) s26839x0_1 s26839x1_2
private theorem p26839x0_1 : Sum (page 26839) 0 32 34289 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26839x1_2 : Sum (page 26839) 32 32 (-27676) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26839x0_2 : Sum (page 26839) 0 64 6613 := join (a:=0) (n:=32) (m:=32) (z:=34289) (w:=(-27676)) p26839x0_1 p26839x1_2
private theorem p26839x2_3 : Sum (page 26839) 64 32 (-35368) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26839x3_4 : Sum (page 26839) 96 32 25104 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26839x4_5 : Sum (page 26839) 128 16 (-10331) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26839x3_5 : Sum (page 26839) 96 48 14773 := join (a:=96) (n:=32) (m:=16) (z:=25104) (w:=(-10331)) p26839x3_4 p26839x4_5
private theorem p26839x2_5 : Sum (page 26839) 64 80 (-20595) := join (a:=64) (n:=32) (m:=48) (z:=(-35368)) (w:=14773) p26839x2_3 p26839x3_5
private theorem p26839x0_5 : Sum (page 26839) 0 144 (-13982) := join (a:=0) (n:=64) (m:=80) (z:=6613) (w:=(-20595)) p26839x0_2 p26839x2_5
private theorem r26839 : Mixed 26839 26840 := rect_one (certify (K:=252) (blocks:=144) (s:=(-381)) (t:=(-13982)) (by decide +kernel) s26839x0_2 p26839x0_5 (by decide +kernel))
private theorem g26839 : Mixed 26840 26849 := from_sparse (skip_interval (n:=9) (w:=0x20048080a04088080608) (by decide +kernel))
private theorem s26849x0_1 : Sum (candidate 26849) 1 192 (-1162) := checked (by decide +kernel)
private theorem s26849x1_2 : Sum (candidate 26849) 193 60 762 := checked (by decide +kernel)
private theorem s26849x0_2 : Sum (candidate 26849) 1 252 (-400) := join (a:=1) (n:=192) (m:=60) (z:=(-1162)) (w:=762) s26849x0_1 s26849x1_2
private theorem p26849x0_1 : Sum (page 26849) 0 32 34324 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26849x1_2 : Sum (page 26849) 32 32 (-27669) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26849x0_2 : Sum (page 26849) 0 64 6655 := join (a:=0) (n:=32) (m:=32) (z:=34324) (w:=(-27669)) p26849x0_1 p26849x1_2
private theorem p26849x2_3 : Sum (page 26849) 64 32 (-35364) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26849x3_4 : Sum (page 26849) 96 32 25074 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26849x4_5 : Sum (page 26849) 128 16 (-10328) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26849x3_5 : Sum (page 26849) 96 48 14746 := join (a:=96) (n:=32) (m:=16) (z:=25074) (w:=(-10328)) p26849x3_4 p26849x4_5
private theorem p26849x2_5 : Sum (page 26849) 64 80 (-20618) := join (a:=64) (n:=32) (m:=48) (z:=(-35364)) (w:=14746) p26849x2_3 p26849x3_5
private theorem p26849x0_5 : Sum (page 26849) 0 144 (-13963) := join (a:=0) (n:=64) (m:=80) (z:=6655) (w:=(-20618)) p26849x0_2 p26849x2_5
private theorem r26849 : Mixed 26849 26850 := rect_one (certify (K:=252) (blocks:=144) (s:=(-400)) (t:=(-13963)) (by decide +kernel) s26849x0_2 p26849x0_5 (by decide +kernel))
private theorem g26849 : Mixed 26850 26861 := from_sparse (skip_interval (n:=11) (w:=0x100602358200a02018101602) (by decide +kernel))
private theorem s26861x0_1 : Sum (candidate 26861) 1 192 (-1140) := checked (by decide +kernel)
private theorem s26861x1_2 : Sum (candidate 26861) 193 62 616 := checked (by decide +kernel)
private theorem s26861x0_2 : Sum (candidate 26861) 1 254 (-524) := join (a:=1) (n:=192) (m:=62) (z:=(-1140)) (w:=616) s26861x0_1 s26861x1_2
private theorem p26861x0_1 : Sum (page 26861) 0 32 34269 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26861x1_2 : Sum (page 26861) 32 32 (-27658) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26861x0_2 : Sum (page 26861) 0 64 6611 := join (a:=0) (n:=32) (m:=32) (z:=34269) (w:=(-27658)) p26861x0_1 p26861x1_2
private theorem p26861x2_3 : Sum (page 26861) 64 32 (-35258) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26861x3_4 : Sum (page 26861) 96 32 25018 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26861x4_5 : Sum (page 26861) 128 15 (-7784) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26861x3_5 : Sum (page 26861) 96 47 17234 := join (a:=96) (n:=32) (m:=15) (z:=25018) (w:=(-7784)) p26861x3_4 p26861x4_5
private theorem p26861x2_5 : Sum (page 26861) 64 79 (-18024) := join (a:=64) (n:=32) (m:=47) (z:=(-35258)) (w:=17234) p26861x2_3 p26861x3_5
private theorem p26861x0_5 : Sum (page 26861) 0 143 (-11413) := join (a:=0) (n:=64) (m:=79) (z:=6611) (w:=(-18024)) p26861x0_2 p26861x2_5
private theorem r26861 : Mixed 26861 26862 := rect_one (certify (K:=254) (blocks:=143) (s:=(-524)) (t:=(-11413)) (by decide +kernel) s26861x0_2 p26861x0_5 (by decide +kernel))
private theorem g26861 : Mixed 26862 26863 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s26863x0_1 : Sum (candidate 26863) 1 192 (-1172) := checked (by decide +kernel)
private theorem s26863x1_2 : Sum (candidate 26863) 193 62 608 := checked (by decide +kernel)
private theorem s26863x0_2 : Sum (candidate 26863) 1 254 (-564) := join (a:=1) (n:=192) (m:=62) (z:=(-1172)) (w:=608) s26863x0_1 s26863x1_2
private theorem p26863x0_1 : Sum (page 26863) 0 32 34301 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26863x1_2 : Sum (page 26863) 32 32 (-27667) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26863x0_2 : Sum (page 26863) 0 64 6634 := join (a:=0) (n:=32) (m:=32) (z:=34301) (w:=(-27667)) p26863x0_1 p26863x1_2
private theorem p26863x2_3 : Sum (page 26863) 64 32 (-35222) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26863x3_4 : Sum (page 26863) 96 32 25026 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26863x4_5 : Sum (page 26863) 128 15 (-7811) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26863x3_5 : Sum (page 26863) 96 47 17215 := join (a:=96) (n:=32) (m:=15) (z:=25026) (w:=(-7811)) p26863x3_4 p26863x4_5
private theorem p26863x2_5 : Sum (page 26863) 64 79 (-18007) := join (a:=64) (n:=32) (m:=47) (z:=(-35222)) (w:=17215) p26863x2_3 p26863x3_5
private theorem p26863x0_5 : Sum (page 26863) 0 143 (-11373) := join (a:=0) (n:=64) (m:=79) (z:=6634) (w:=(-18007)) p26863x0_2 p26863x2_5
private theorem r26863 : Mixed 26863 26864 := rect_one (certify (K:=254) (blocks:=143) (s:=(-564)) (t:=(-11373)) (by decide +kernel) s26863x0_2 p26863x0_5 (by decide +kernel))
private theorem g26863 : Mixed 26864 26879 := from_sparse (skip_interval (n:=15) (w:=0x80604158080e0801808c204218083610) (by decide +kernel))
private theorem s26879x0_1 : Sum (candidate 26879) 1 192 (-1184) := checked (by decide +kernel)
private theorem s26879x1_2 : Sum (candidate 26879) 193 62 593 := checked (by decide +kernel)
private theorem s26879x0_2 : Sum (candidate 26879) 1 254 (-591) := join (a:=1) (n:=192) (m:=62) (z:=(-1184)) (w:=593) s26879x0_1 s26879x1_2
private theorem p26879x0_1 : Sum (page 26879) 0 32 34281 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26879x1_2 : Sum (page 26879) 32 32 (-27610) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26879x0_2 : Sum (page 26879) 0 64 6671 := join (a:=0) (n:=32) (m:=32) (z:=34281) (w:=(-27610)) p26879x0_1 p26879x1_2
private theorem p26879x2_3 : Sum (page 26879) 64 32 (-35190) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26879x3_4 : Sum (page 26879) 96 32 24977 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26879x4_5 : Sum (page 26879) 128 15 (-7804) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26879x3_5 : Sum (page 26879) 96 47 17173 := join (a:=96) (n:=32) (m:=15) (z:=24977) (w:=(-7804)) p26879x3_4 p26879x4_5
private theorem p26879x2_5 : Sum (page 26879) 64 79 (-18017) := join (a:=64) (n:=32) (m:=47) (z:=(-35190)) (w:=17173) p26879x2_3 p26879x3_5
private theorem p26879x0_5 : Sum (page 26879) 0 143 (-11346) := join (a:=0) (n:=64) (m:=79) (z:=6671) (w:=(-18017)) p26879x0_2 p26879x2_5
private theorem r26879 : Mixed 26879 26880 := rect_one (certify (K:=254) (blocks:=143) (s:=(-591)) (t:=(-11346)) (by decide +kernel) s26879x0_2 p26879x0_5 (by decide +kernel))
private theorem g26879 : Mixed 26880 26881 := from_sparse (skip_interval (n:=1) (w:=0x69) (by decide +kernel))
private theorem s26881x0_1 : Sum (candidate 26881) 1 192 (-1139) := checked (by decide +kernel)
private theorem s26881x1_2 : Sum (candidate 26881) 193 62 609 := checked (by decide +kernel)
private theorem s26881x0_2 : Sum (candidate 26881) 1 254 (-530) := join (a:=1) (n:=192) (m:=62) (z:=(-1139)) (w:=609) s26881x0_1 s26881x1_2
private theorem p26881x0_1 : Sum (page 26881) 0 32 34257 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26881x1_2 : Sum (page 26881) 32 32 (-27611) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26881x0_2 : Sum (page 26881) 0 64 6646 := join (a:=0) (n:=32) (m:=32) (z:=34257) (w:=(-27611)) p26881x0_1 p26881x1_2
private theorem p26881x2_3 : Sum (page 26881) 64 32 (-35195) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26881x3_4 : Sum (page 26881) 96 32 24951 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26881x4_5 : Sum (page 26881) 128 15 (-7809) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26881x3_5 : Sum (page 26881) 96 47 17142 := join (a:=96) (n:=32) (m:=15) (z:=24951) (w:=(-7809)) p26881x3_4 p26881x4_5
private theorem p26881x2_5 : Sum (page 26881) 64 79 (-18053) := join (a:=64) (n:=32) (m:=47) (z:=(-35195)) (w:=17142) p26881x2_3 p26881x3_5
private theorem p26881x0_5 : Sum (page 26881) 0 143 (-11407) := join (a:=0) (n:=64) (m:=79) (z:=6646) (w:=(-18053)) p26881x0_2 p26881x2_5
private theorem r26881 : Mixed 26881 26882 := rect_one (certify (K:=254) (blocks:=143) (s:=(-530)) (t:=(-11407)) (by decide +kernel) s26881x0_2 p26881x0_5 (by decide +kernel))
private theorem g26881 : Mixed 26882 26891 := from_sparse (skip_interval (n:=9) (w:=0x2018200e02028101202) (by decide +kernel))
private theorem s26891x0_1 : Sum (candidate 26891) 1 192 (-1109) := checked (by decide +kernel)
private theorem s26891x1_2 : Sum (candidate 26891) 193 61 664 := checked (by decide +kernel)
private theorem s26891x0_2 : Sum (candidate 26891) 1 253 (-445) := join (a:=1) (n:=192) (m:=61) (z:=(-1109)) (w:=664) s26891x0_1 s26891x1_2
private theorem p26891x0_1 : Sum (page 26891) 0 32 34278 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26891x1_2 : Sum (page 26891) 32 32 (-27648) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26891x0_2 : Sum (page 26891) 0 64 6630 := join (a:=0) (n:=32) (m:=32) (z:=34278) (w:=(-27648)) p26891x0_1 p26891x1_2
private theorem p26891x2_3 : Sum (page 26891) 64 32 (-35219) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26891x3_4 : Sum (page 26891) 96 32 24969 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26891x4_5 : Sum (page 26891) 128 15 (-7825) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26891x3_5 : Sum (page 26891) 96 47 17144 := join (a:=96) (n:=32) (m:=15) (z:=24969) (w:=(-7825)) p26891x3_4 p26891x4_5
private theorem p26891x2_5 : Sum (page 26891) 64 79 (-18075) := join (a:=64) (n:=32) (m:=47) (z:=(-35219)) (w:=17144) p26891x2_3 p26891x3_5
private theorem p26891x0_5 : Sum (page 26891) 0 143 (-11445) := join (a:=0) (n:=64) (m:=79) (z:=6630) (w:=(-18075)) p26891x0_2 p26891x2_5
private theorem r26891 : Mixed 26891 26892 := rect_one (certify (K:=253) (blocks:=143) (s:=(-445)) (t:=(-11445)) (by decide +kernel) s26891x0_2 p26891x0_5 (by decide +kernel))
private theorem g26891 : Mixed 26892 26893 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s26893x0_1 : Sum (candidate 26893) 1 192 (-1095) := checked (by decide +kernel)
private theorem s26893x1_2 : Sum (candidate 26893) 193 61 663 := checked (by decide +kernel)
private theorem s26893x0_2 : Sum (candidate 26893) 1 253 (-432) := join (a:=1) (n:=192) (m:=61) (z:=(-1095)) (w:=663) s26893x0_1 s26893x1_2
private theorem p26893x0_1 : Sum (page 26893) 0 32 34264 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26893x1_2 : Sum (page 26893) 32 32 (-27613) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26893x0_2 : Sum (page 26893) 0 64 6651 := join (a:=0) (n:=32) (m:=32) (z:=34264) (w:=(-27613)) p26893x0_1 p26893x1_2
private theorem p26893x2_3 : Sum (page 26893) 64 32 (-35223) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26893x3_4 : Sum (page 26893) 96 32 24956 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26893x4_5 : Sum (page 26893) 128 15 (-7842) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26893x3_5 : Sum (page 26893) 96 47 17114 := join (a:=96) (n:=32) (m:=15) (z:=24956) (w:=(-7842)) p26893x3_4 p26893x4_5
private theorem p26893x2_5 : Sum (page 26893) 64 79 (-18109) := join (a:=64) (n:=32) (m:=47) (z:=(-35223)) (w:=17114) p26893x2_3 p26893x3_5
private theorem p26893x0_5 : Sum (page 26893) 0 143 (-11458) := join (a:=0) (n:=64) (m:=79) (z:=6651) (w:=(-18109)) p26893x0_2 p26893x2_5
private theorem r26893 : Mixed 26893 26894 := rect_one (certify (K:=253) (blocks:=143) (s:=(-432)) (t:=(-11458)) (by decide +kernel) s26893x0_2 p26893x0_5 (by decide +kernel))
private theorem g26893 : Mixed 26894 26903 := from_sparse (skip_interval (n:=9) (w:=0x2048104a02068400602) (by decide +kernel))
private theorem s26903x0_1 : Sum (candidate 26903) 1 192 (-1055) := checked (by decide +kernel)
private theorem s26903x1_2 : Sum (candidate 26903) 193 61 599 := checked (by decide +kernel)
private theorem s26903x0_2 : Sum (candidate 26903) 1 253 (-456) := join (a:=1) (n:=192) (m:=61) (z:=(-1055)) (w:=599) s26903x0_1 s26903x1_2
private theorem p26903x0_1 : Sum (page 26903) 0 32 34224 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26903x1_2 : Sum (page 26903) 32 32 (-27558) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26903x0_2 : Sum (page 26903) 0 64 6666 := join (a:=0) (n:=32) (m:=32) (z:=34224) (w:=(-27558)) p26903x0_1 p26903x1_2
private theorem p26903x2_3 : Sum (page 26903) 64 32 (-35259) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26903x3_4 : Sum (page 26903) 96 32 24984 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26903x4_5 : Sum (page 26903) 128 15 (-7825) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26903x3_5 : Sum (page 26903) 96 47 17159 := join (a:=96) (n:=32) (m:=15) (z:=24984) (w:=(-7825)) p26903x3_4 p26903x4_5
private theorem p26903x2_5 : Sum (page 26903) 64 79 (-18100) := join (a:=64) (n:=32) (m:=47) (z:=(-35259)) (w:=17159) p26903x2_3 p26903x3_5
private theorem p26903x0_5 : Sum (page 26903) 0 143 (-11434) := join (a:=0) (n:=64) (m:=79) (z:=6666) (w:=(-18100)) p26903x0_2 p26903x2_5
private theorem r26903 : Mixed 26903 26904 := rect_one (certify (K:=253) (blocks:=143) (s:=(-456)) (t:=(-11434)) (by decide +kernel) s26903x0_2 p26903x0_5 (by decide +kernel))
private theorem g26903 : Mixed 26904 26921 := from_sparse (skip_interval (n:=17) (w:=0x80d8081604028080620088088e04018080a08) (by decide +kernel))
private theorem s26921x0_1 : Sum (candidate 26921) 1 192 (-1213) := checked (by decide +kernel)
private theorem s26921x1_2 : Sum (candidate 26921) 193 61 640 := checked (by decide +kernel)
private theorem s26921x0_2 : Sum (candidate 26921) 1 253 (-573) := join (a:=1) (n:=192) (m:=61) (z:=(-1213)) (w:=640) s26921x0_1 s26921x1_2
private theorem p26921x0_1 : Sum (page 26921) 0 32 34176 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26921x1_2 : Sum (page 26921) 32 32 (-27541) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26921x0_2 : Sum (page 26921) 0 64 6635 := join (a:=0) (n:=32) (m:=32) (z:=34176) (w:=(-27541)) p26921x0_1 p26921x1_2
private theorem p26921x2_3 : Sum (page 26921) 64 32 (-35156) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26921x3_4 : Sum (page 26921) 96 32 24965 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26921x4_5 : Sum (page 26921) 128 15 (-7761) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p26921x3_5 : Sum (page 26921) 96 47 17204 := join (a:=96) (n:=32) (m:=15) (z:=24965) (w:=(-7761)) p26921x3_4 p26921x4_5
private theorem p26921x2_5 : Sum (page 26921) 64 79 (-17952) := join (a:=64) (n:=32) (m:=47) (z:=(-35156)) (w:=17204) p26921x2_3 p26921x3_5
private theorem p26921x0_5 : Sum (page 26921) 0 143 (-11317) := join (a:=0) (n:=64) (m:=79) (z:=6635) (w:=(-17952)) p26921x0_2 p26921x2_5
private theorem r26921 : Mixed 26921 26922 := rect_one (certify (K:=253) (blocks:=143) (s:=(-573)) (t:=(-11317)) (by decide +kernel) s26921x0_2 p26921x0_5 (by decide +kernel))
private theorem g26921 : Mixed 26922 26927 := from_sparse (skip_interval (n:=5) (w:=0x2018101a02) (by decide +kernel))
private theorem h0_1 : Mixed 26459 26460 := r26459
private theorem h1_2 : Mixed 26460 26479 := g26459
private theorem h2_3 : Mixed 26479 26480 := r26479
private theorem h1_3 : Mixed 26460 26480 := mixed_join (b:=26479) h1_2 h2_3
private theorem h0_3 : Mixed 26459 26480 := mixed_join (b:=26460) h0_1 h1_3
private theorem h3_4 : Mixed 26480 26489 := g26479
private theorem h4_5 : Mixed 26489 26490 := r26489
private theorem h5_6 : Mixed 26490 26497 := g26489
private theorem h4_6 : Mixed 26489 26497 := mixed_join (b:=26490) h4_5 h5_6
private theorem h3_6 : Mixed 26480 26497 := mixed_join (b:=26489) h3_4 h4_6
private theorem h0_6 : Mixed 26459 26497 := mixed_join (b:=26480) h0_3 h3_6
private theorem h6_7 : Mixed 26497 26498 := r26497
private theorem h7_8 : Mixed 26498 26501 := g26497
private theorem h8_9 : Mixed 26501 26502 := r26501
private theorem h7_9 : Mixed 26498 26502 := mixed_join (b:=26501) h7_8 h8_9
private theorem h6_9 : Mixed 26497 26502 := mixed_join (b:=26498) h6_7 h7_9
private theorem h9_10 : Mixed 26502 26513 := g26501
private theorem h10_11 : Mixed 26513 26514 := r26513
private theorem h11_12 : Mixed 26514 26539 := g26513
private theorem h10_12 : Mixed 26513 26539 := mixed_join (b:=26514) h10_11 h11_12
private theorem h9_12 : Mixed 26502 26539 := mixed_join (b:=26513) h9_10 h10_12
private theorem h6_12 : Mixed 26497 26539 := mixed_join (b:=26502) h6_9 h9_12
private theorem h0_12 : Mixed 26459 26539 := mixed_join (b:=26497) h0_6 h6_12
private theorem h12_13 : Mixed 26539 26540 := r26539
private theorem h13_14 : Mixed 26540 26557 := g26539
private theorem h14_15 : Mixed 26557 26558 := r26557
private theorem h13_15 : Mixed 26540 26558 := mixed_join (b:=26557) h13_14 h14_15
private theorem h12_15 : Mixed 26539 26558 := mixed_join (b:=26540) h12_13 h13_15
private theorem h15_16 : Mixed 26558 26561 := g26557
private theorem h16_17 : Mixed 26561 26562 := r26561
private theorem h17_18 : Mixed 26562 26569 := g26561
private theorem h16_18 : Mixed 26561 26569 := mixed_join (b:=26562) h16_17 h17_18
private theorem h15_18 : Mixed 26558 26569 := mixed_join (b:=26561) h15_16 h16_18
private theorem h12_18 : Mixed 26539 26569 := mixed_join (b:=26558) h12_15 h15_18
private theorem h18_19 : Mixed 26569 26570 := r26569
private theorem h19_20 : Mixed 26570 26573 := g26569
private theorem h20_21 : Mixed 26573 26574 := r26573
private theorem h19_21 : Mixed 26570 26574 := mixed_join (b:=26573) h19_20 h20_21
private theorem h18_21 : Mixed 26569 26574 := mixed_join (b:=26570) h18_19 h19_21
private theorem h21_22 : Mixed 26574 26591 := g26573
private theorem h22_23 : Mixed 26591 26592 := r26591
private theorem h23_24 : Mixed 26592 26597 := g26591
private theorem h22_24 : Mixed 26591 26597 := mixed_join (b:=26592) h22_23 h23_24
private theorem h21_24 : Mixed 26574 26597 := mixed_join (b:=26591) h21_22 h22_24
private theorem h18_24 : Mixed 26569 26597 := mixed_join (b:=26574) h18_21 h21_24
private theorem h12_24 : Mixed 26539 26597 := mixed_join (b:=26569) h12_18 h18_24
private theorem h0_24 : Mixed 26459 26597 := mixed_join (b:=26539) h0_12 h12_24
private theorem h24_25 : Mixed 26597 26598 := r26597
private theorem h25_26 : Mixed 26598 26627 := g26597
private theorem h26_27 : Mixed 26627 26628 := r26627
private theorem h25_27 : Mixed 26598 26628 := mixed_join (b:=26627) h25_26 h26_27
private theorem h24_27 : Mixed 26597 26628 := mixed_join (b:=26598) h24_25 h25_27
private theorem h27_28 : Mixed 26628 26633 := g26627
private theorem h28_29 : Mixed 26633 26634 := r26633
private theorem h29_30 : Mixed 26634 26641 := g26633
private theorem h28_30 : Mixed 26633 26641 := mixed_join (b:=26634) h28_29 h29_30
private theorem h27_30 : Mixed 26628 26641 := mixed_join (b:=26633) h27_28 h28_30
private theorem h24_30 : Mixed 26597 26641 := mixed_join (b:=26628) h24_27 h27_30
private theorem h30_31 : Mixed 26641 26642 := r26641
private theorem h31_32 : Mixed 26642 26647 := g26641
private theorem h32_33 : Mixed 26647 26648 := r26647
private theorem h31_33 : Mixed 26642 26648 := mixed_join (b:=26647) h31_32 h32_33
private theorem h30_33 : Mixed 26641 26648 := mixed_join (b:=26642) h30_31 h31_33
private theorem h33_34 : Mixed 26648 26669 := g26647
private theorem h34_35 : Mixed 26669 26670 := r26669
private theorem h35_36 : Mixed 26670 26681 := g26669
private theorem h34_36 : Mixed 26669 26681 := mixed_join (b:=26670) h34_35 h35_36
private theorem h33_36 : Mixed 26648 26681 := mixed_join (b:=26669) h33_34 h34_36
private theorem h30_36 : Mixed 26641 26681 := mixed_join (b:=26648) h30_33 h33_36
private theorem h24_36 : Mixed 26597 26681 := mixed_join (b:=26641) h24_30 h30_36
private theorem h36_37 : Mixed 26681 26682 := r26681
private theorem h37_38 : Mixed 26682 26683 := g26681
private theorem h38_39 : Mixed 26683 26684 := r26683
private theorem h37_39 : Mixed 26682 26684 := mixed_join (b:=26683) h37_38 h38_39
private theorem h36_39 : Mixed 26681 26684 := mixed_join (b:=26682) h36_37 h37_39
private theorem h39_40 : Mixed 26684 26687 := g26683
private theorem h40_41 : Mixed 26687 26688 := r26687
private theorem h41_42 : Mixed 26688 26693 := g26687
private theorem h40_42 : Mixed 26687 26693 := mixed_join (b:=26688) h40_41 h41_42
private theorem h39_42 : Mixed 26684 26693 := mixed_join (b:=26687) h39_40 h40_42
private theorem h36_42 : Mixed 26681 26693 := mixed_join (b:=26684) h36_39 h39_42
private theorem h42_43 : Mixed 26693 26694 := r26693
private theorem h43_44 : Mixed 26694 26699 := g26693
private theorem h44_45 : Mixed 26699 26700 := r26699
private theorem h43_45 : Mixed 26694 26700 := mixed_join (b:=26699) h43_44 h44_45
private theorem h42_45 : Mixed 26693 26700 := mixed_join (b:=26694) h42_43 h43_45
private theorem h45_46 : Mixed 26700 26701 := g26699
private theorem h46_47 : Mixed 26701 26702 := r26701
private theorem h47_48 : Mixed 26702 26711 := g26701
private theorem h46_48 : Mixed 26701 26711 := mixed_join (b:=26702) h46_47 h47_48
private theorem h45_48 : Mixed 26700 26711 := mixed_join (b:=26701) h45_46 h46_48
private theorem h42_48 : Mixed 26693 26711 := mixed_join (b:=26700) h42_45 h45_48
private theorem h36_48 : Mixed 26681 26711 := mixed_join (b:=26693) h36_42 h42_48
private theorem h24_48 : Mixed 26597 26711 := mixed_join (b:=26681) h24_36 h36_48
private theorem h0_48 : Mixed 26459 26711 := mixed_join (b:=26597) h0_24 h24_48
private theorem h48_49 : Mixed 26711 26712 := r26711
private theorem h49_50 : Mixed 26712 26713 := g26711
private theorem h50_51 : Mixed 26713 26714 := r26713
private theorem h49_51 : Mixed 26712 26714 := mixed_join (b:=26713) h49_50 h50_51
private theorem h48_51 : Mixed 26711 26714 := mixed_join (b:=26712) h48_49 h49_51
private theorem h51_52 : Mixed 26714 26717 := g26713
private theorem h52_53 : Mixed 26717 26718 := r26717
private theorem h53_54 : Mixed 26718 26723 := g26717
private theorem h52_54 : Mixed 26717 26723 := mixed_join (b:=26718) h52_53 h53_54
private theorem h51_54 : Mixed 26714 26723 := mixed_join (b:=26717) h51_52 h52_54
private theorem h48_54 : Mixed 26711 26723 := mixed_join (b:=26714) h48_51 h51_54
private theorem h54_55 : Mixed 26723 26724 := r26723
private theorem h55_56 : Mixed 26724 26729 := g26723
private theorem h56_57 : Mixed 26729 26730 := r26729
private theorem h55_57 : Mixed 26724 26730 := mixed_join (b:=26729) h55_56 h56_57
private theorem h54_57 : Mixed 26723 26730 := mixed_join (b:=26724) h54_55 h55_57
private theorem h57_58 : Mixed 26730 26731 := g26729
private theorem h58_59 : Mixed 26731 26732 := r26731
private theorem h59_60 : Mixed 26732 26737 := g26731
private theorem h58_60 : Mixed 26731 26737 := mixed_join (b:=26732) h58_59 h59_60
private theorem h57_60 : Mixed 26730 26737 := mixed_join (b:=26731) h57_58 h58_60
private theorem h54_60 : Mixed 26723 26737 := mixed_join (b:=26730) h54_57 h57_60
private theorem h48_60 : Mixed 26711 26737 := mixed_join (b:=26723) h48_54 h54_60
private theorem h60_61 : Mixed 26737 26738 := r26737
private theorem h61_62 : Mixed 26738 26759 := g26737
private theorem h62_63 : Mixed 26759 26760 := r26759
private theorem h61_63 : Mixed 26738 26760 := mixed_join (b:=26759) h61_62 h62_63
private theorem h60_63 : Mixed 26737 26760 := mixed_join (b:=26738) h60_61 h61_63
private theorem h63_64 : Mixed 26760 26777 := g26759
private theorem h64_65 : Mixed 26777 26778 := r26777
private theorem h65_66 : Mixed 26778 26783 := g26777
private theorem h64_66 : Mixed 26777 26783 := mixed_join (b:=26778) h64_65 h65_66
private theorem h63_66 : Mixed 26760 26783 := mixed_join (b:=26777) h63_64 h64_66
private theorem h60_66 : Mixed 26737 26783 := mixed_join (b:=26760) h60_63 h63_66
private theorem h66_67 : Mixed 26783 26784 := r26783
private theorem h67_68 : Mixed 26784 26801 := g26783
private theorem h68_69 : Mixed 26801 26802 := r26801
private theorem h67_69 : Mixed 26784 26802 := mixed_join (b:=26801) h67_68 h68_69
private theorem h66_69 : Mixed 26783 26802 := mixed_join (b:=26784) h66_67 h67_69
private theorem h69_70 : Mixed 26802 26813 := g26801
private theorem h70_71 : Mixed 26813 26814 := r26813
private theorem h71_72 : Mixed 26814 26821 := g26813
private theorem h70_72 : Mixed 26813 26821 := mixed_join (b:=26814) h70_71 h71_72
private theorem h69_72 : Mixed 26802 26821 := mixed_join (b:=26813) h69_70 h70_72
private theorem h66_72 : Mixed 26783 26821 := mixed_join (b:=26802) h66_69 h69_72
private theorem h60_72 : Mixed 26737 26821 := mixed_join (b:=26783) h60_66 h66_72
private theorem h48_72 : Mixed 26711 26821 := mixed_join (b:=26737) h48_60 h60_72
private theorem h72_73 : Mixed 26821 26822 := r26821
private theorem h73_74 : Mixed 26822 26833 := g26821
private theorem h74_75 : Mixed 26833 26834 := r26833
private theorem h73_75 : Mixed 26822 26834 := mixed_join (b:=26833) h73_74 h74_75
private theorem h72_75 : Mixed 26821 26834 := mixed_join (b:=26822) h72_73 h73_75
private theorem h75_76 : Mixed 26834 26839 := g26833
private theorem h76_77 : Mixed 26839 26840 := r26839
private theorem h77_78 : Mixed 26840 26849 := g26839
private theorem h76_78 : Mixed 26839 26849 := mixed_join (b:=26840) h76_77 h77_78
private theorem h75_78 : Mixed 26834 26849 := mixed_join (b:=26839) h75_76 h76_78
private theorem h72_78 : Mixed 26821 26849 := mixed_join (b:=26834) h72_75 h75_78
private theorem h78_79 : Mixed 26849 26850 := r26849
private theorem h79_80 : Mixed 26850 26861 := g26849
private theorem h80_81 : Mixed 26861 26862 := r26861
private theorem h79_81 : Mixed 26850 26862 := mixed_join (b:=26861) h79_80 h80_81
private theorem h78_81 : Mixed 26849 26862 := mixed_join (b:=26850) h78_79 h79_81
private theorem h81_82 : Mixed 26862 26863 := g26861
private theorem h82_83 : Mixed 26863 26864 := r26863
private theorem h83_84 : Mixed 26864 26879 := g26863
private theorem h82_84 : Mixed 26863 26879 := mixed_join (b:=26864) h82_83 h83_84
private theorem h81_84 : Mixed 26862 26879 := mixed_join (b:=26863) h81_82 h82_84
private theorem h78_84 : Mixed 26849 26879 := mixed_join (b:=26862) h78_81 h81_84
private theorem h72_84 : Mixed 26821 26879 := mixed_join (b:=26849) h72_78 h78_84
private theorem h84_85 : Mixed 26879 26880 := r26879
private theorem h85_86 : Mixed 26880 26881 := g26879
private theorem h86_87 : Mixed 26881 26882 := r26881
private theorem h85_87 : Mixed 26880 26882 := mixed_join (b:=26881) h85_86 h86_87
private theorem h84_87 : Mixed 26879 26882 := mixed_join (b:=26880) h84_85 h85_87
private theorem h87_88 : Mixed 26882 26891 := g26881
private theorem h88_89 : Mixed 26891 26892 := r26891
private theorem h89_90 : Mixed 26892 26893 := g26891
private theorem h88_90 : Mixed 26891 26893 := mixed_join (b:=26892) h88_89 h89_90
private theorem h87_90 : Mixed 26882 26893 := mixed_join (b:=26891) h87_88 h88_90
private theorem h84_90 : Mixed 26879 26893 := mixed_join (b:=26882) h84_87 h87_90
private theorem h90_91 : Mixed 26893 26894 := r26893
private theorem h91_92 : Mixed 26894 26903 := g26893
private theorem h92_93 : Mixed 26903 26904 := r26903
private theorem h91_93 : Mixed 26894 26904 := mixed_join (b:=26903) h91_92 h92_93
private theorem h90_93 : Mixed 26893 26904 := mixed_join (b:=26894) h90_91 h91_93
private theorem h93_94 : Mixed 26904 26921 := g26903
private theorem h94_95 : Mixed 26921 26922 := r26921
private theorem h95_96 : Mixed 26922 26927 := g26921
private theorem h94_96 : Mixed 26921 26927 := mixed_join (b:=26922) h94_95 h95_96
private theorem h93_96 : Mixed 26904 26927 := mixed_join (b:=26921) h93_94 h94_96
private theorem h90_96 : Mixed 26893 26927 := mixed_join (b:=26904) h90_93 h93_96
private theorem h84_96 : Mixed 26879 26927 := mixed_join (b:=26893) h84_90 h90_96
private theorem h72_96 : Mixed 26821 26927 := mixed_join (b:=26879) h72_84 h84_96
private theorem h48_96 : Mixed 26711 26927 := mixed_join (b:=26821) h48_72 h72_96
private theorem h0_96 : Mixed 26459 26927 := mixed_join (b:=26711) h0_48 h48_96
public theorem rows : Mixed 26459 26927 := h0_96
end ButheNumeric.Rect.RectGroup062
