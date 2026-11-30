module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup081
private theorem s35869x0_1 : Sum (candidate 35869) 1 192 (-478) := checked (by decide +kernel)
private theorem s35869x1_2 : Sum (candidate 35869) 193 27 (-876) := checked (by decide +kernel)
private theorem s35869x0_2 : Sum (candidate 35869) 1 219 (-1354) := join (a:=1) (n:=192) (m:=27) (z:=(-478)) (w:=(-876)) s35869x0_1 s35869x1_2
private theorem p35869x0_1 : Sum (page 35869) 0 32 25725 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35869x1_2 : Sum (page 35869) 32 32 (-20749) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35869x0_2 : Sum (page 35869) 0 64 4976 := join (a:=0) (n:=32) (m:=32) (z:=25725) (w:=(-20749)) p35869x0_1 p35869x1_2
private theorem p35869x2_3 : Sum (page 35869) 64 32 (-26392) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35869x3_4 : Sum (page 35869) 96 28 28903 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35869x2_4 : Sum (page 35869) 64 60 2511 := join (a:=64) (n:=32) (m:=28) (z:=(-26392)) (w:=28903) p35869x2_3 p35869x3_4
private theorem p35869x0_4 : Sum (page 35869) 0 124 7487 := join (a:=0) (n:=64) (m:=60) (z:=4976) (w:=2511) p35869x0_2 p35869x2_4
private theorem r35869 : Mixed 35869 35870 := rect_one (certify (K:=219) (blocks:=124) (s:=(-1354)) (t:=7487) (by decide +kernel) s35869x0_2 p35869x0_4 (by decide +kernel))
private theorem g35869 : Mixed 35870 35879 := from_sparse (skip_interval (n:=9) (w:=0x201810fa020e8800602) (by decide +kernel))
private theorem s35879x0_1 : Sum (candidate 35879) 1 192 (-484) := checked (by decide +kernel)
private theorem s35879x1_2 : Sum (candidate 35879) 193 27 (-830) := checked (by decide +kernel)
private theorem s35879x0_2 : Sum (candidate 35879) 1 219 (-1314) := join (a:=1) (n:=192) (m:=27) (z:=(-484)) (w:=(-830)) s35879x0_1 s35879x1_2
private theorem p35879x0_1 : Sum (page 35879) 0 32 25612 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35879x1_2 : Sum (page 35879) 32 32 (-20640) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35879x0_2 : Sum (page 35879) 0 64 4972 := join (a:=0) (n:=32) (m:=32) (z:=25612) (w:=(-20640)) p35879x0_1 p35879x1_2
private theorem p35879x2_3 : Sum (page 35879) 64 32 (-26413) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35879x3_4 : Sum (page 35879) 96 28 28888 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35879x2_4 : Sum (page 35879) 64 60 2475 := join (a:=64) (n:=32) (m:=28) (z:=(-26413)) (w:=28888) p35879x2_3 p35879x3_4
private theorem p35879x0_4 : Sum (page 35879) 0 124 7447 := join (a:=0) (n:=64) (m:=60) (z:=4972) (w:=2475) p35879x0_2 p35879x2_4
private theorem r35879 : Mixed 35879 35880 := rect_one (certify (K:=219) (blocks:=124) (s:=(-1314)) (t:=7447) (by decide +kernel) s35879x0_2 p35879x0_4 (by decide +kernel))
private theorem g35879 : Mixed 35880 35897 := from_sparse (skip_interval (n:=17) (w:=0x8018081604098080610088080a04288086a08) (by decide +kernel))
private theorem s35897x0_1 : Sum (candidate 35897) 1 192 (-534) := checked (by decide +kernel)
private theorem s35897x1_2 : Sum (candidate 35897) 193 27 (-816) := checked (by decide +kernel)
private theorem s35897x0_2 : Sum (candidate 35897) 1 219 (-1350) := join (a:=1) (n:=192) (m:=27) (z:=(-534)) (w:=(-816)) s35897x0_1 s35897x1_2
private theorem p35897x0_1 : Sum (page 35897) 0 32 25684 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35897x1_2 : Sum (page 35897) 32 32 (-20687) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35897x0_2 : Sum (page 35897) 0 64 4997 := join (a:=0) (n:=32) (m:=32) (z:=25684) (w:=(-20687)) p35897x0_1 p35897x1_2
private theorem p35897x2_3 : Sum (page 35897) 64 32 (-26386) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35897x3_4 : Sum (page 35897) 96 28 28872 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35897x2_4 : Sum (page 35897) 64 60 2486 := join (a:=64) (n:=32) (m:=28) (z:=(-26386)) (w:=28872) p35897x2_3 p35897x3_4
private theorem p35897x0_4 : Sum (page 35897) 0 124 7483 := join (a:=0) (n:=64) (m:=60) (z:=4997) (w:=2486) p35897x0_2 p35897x2_4
private theorem r35897 : Mixed 35897 35898 := rect_one (certify (K:=219) (blocks:=124) (s:=(-1350)) (t:=7483) (by decide +kernel) s35897x0_2 p35897x0_4 (by decide +kernel))
private theorem g35897 : Mixed 35898 35899 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s35899x0_1 : Sum (candidate 35899) 1 192 (-519) := checked (by decide +kernel)
private theorem s35899x1_2 : Sum (candidate 35899) 193 27 (-829) := checked (by decide +kernel)
private theorem s35899x0_2 : Sum (candidate 35899) 1 219 (-1348) := join (a:=1) (n:=192) (m:=27) (z:=(-519)) (w:=(-829)) s35899x0_1 s35899x1_2
private theorem p35899x0_1 : Sum (page 35899) 0 32 25672 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35899x1_2 : Sum (page 35899) 32 32 (-20668) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35899x0_2 : Sum (page 35899) 0 64 5004 := join (a:=0) (n:=32) (m:=32) (z:=25672) (w:=(-20668)) p35899x0_1 p35899x1_2
private theorem p35899x2_3 : Sum (page 35899) 64 32 (-26386) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35899x3_4 : Sum (page 35899) 96 28 28863 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35899x2_4 : Sum (page 35899) 64 60 2477 := join (a:=64) (n:=32) (m:=28) (z:=(-26386)) (w:=28863) p35899x2_3 p35899x3_4
private theorem p35899x0_4 : Sum (page 35899) 0 124 7481 := join (a:=0) (n:=64) (m:=60) (z:=5004) (w:=2477) p35899x0_2 p35899x2_4
private theorem r35899 : Mixed 35899 35900 := rect_one (certify (K:=219) (blocks:=124) (s:=(-1348)) (t:=7481) (by decide +kernel) s35899x0_2 p35899x0_4 (by decide +kernel))
private theorem g35899 : Mixed 35900 35911 := from_sparse (skip_interval (n:=11) (w:=0x92a04018080a40038081204) (by decide +kernel))
private theorem s35911x0_1 : Sum (candidate 35911) 1 192 (-516) := checked (by decide +kernel)
private theorem s35911x1_2 : Sum (candidate 35911) 193 27 (-820) := checked (by decide +kernel)
private theorem s35911x0_2 : Sum (candidate 35911) 1 219 (-1336) := join (a:=1) (n:=192) (m:=27) (z:=(-516)) (w:=(-820)) s35911x0_1 s35911x1_2
private theorem p35911x0_1 : Sum (page 35911) 0 32 25629 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35911x1_2 : Sum (page 35911) 32 32 (-20690) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35911x0_2 : Sum (page 35911) 0 64 4939 := join (a:=0) (n:=32) (m:=32) (z:=25629) (w:=(-20690)) p35911x0_1 p35911x1_2
private theorem p35911x2_3 : Sum (page 35911) 64 32 (-26401) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35911x3_4 : Sum (page 35911) 96 28 28931 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35911x2_4 : Sum (page 35911) 64 60 2530 := join (a:=64) (n:=32) (m:=28) (z:=(-26401)) (w:=28931) p35911x2_3 p35911x3_4
private theorem p35911x0_4 : Sum (page 35911) 0 124 7469 := join (a:=0) (n:=64) (m:=60) (z:=4939) (w:=2530) p35911x0_2 p35911x2_4
private theorem r35911 : Mixed 35911 35912 := rect_one (certify (K:=219) (blocks:=124) (s:=(-1336)) (t:=7469) (by decide +kernel) s35911x0_2 p35911x0_4 (by decide +kernel))
private theorem g35911 : Mixed 35912 35923 := from_sparse (skip_interval (n:=11) (w:=0x82210048086204028080608) (by decide +kernel))
private theorem s35923x0_1 : Sum (candidate 35923) 1 192 (-554) := checked (by decide +kernel)
private theorem s35923x1_2 : Sum (candidate 35923) 193 27 (-808) := checked (by decide +kernel)
private theorem s35923x0_2 : Sum (candidate 35923) 1 219 (-1362) := join (a:=1) (n:=192) (m:=27) (z:=(-554)) (w:=(-808)) s35923x0_1 s35923x1_2
private theorem p35923x0_1 : Sum (page 35923) 0 32 25650 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35923x1_2 : Sum (page 35923) 32 32 (-20698) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35923x0_2 : Sum (page 35923) 0 64 4952 := join (a:=0) (n:=32) (m:=32) (z:=25650) (w:=(-20698)) p35923x0_1 p35923x1_2
private theorem p35923x2_3 : Sum (page 35923) 64 32 (-26329) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35923x3_4 : Sum (page 35923) 96 28 28872 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35923x2_4 : Sum (page 35923) 64 60 2543 := join (a:=64) (n:=32) (m:=28) (z:=(-26329)) (w:=28872) p35923x2_3 p35923x3_4
private theorem p35923x0_4 : Sum (page 35923) 0 124 7495 := join (a:=0) (n:=64) (m:=60) (z:=4952) (w:=2543) p35923x0_2 p35923x2_4
private theorem r35923 : Mixed 35923 35924 := rect_one (certify (K:=219) (blocks:=124) (s:=(-1362)) (t:=7495) (by decide +kernel) s35923x0_2 p35923x0_4 (by decide +kernel))
private theorem g35923 : Mixed 35924 35933 := from_sparse (skip_interval (n:=9) (w:=0x4018082608128080604) (by decide +kernel))
private theorem s35933x0_1 : Sum (candidate 35933) 1 192 (-603) := checked (by decide +kernel)
private theorem s35933x1_2 : Sum (candidate 35933) 193 27 (-782) := checked (by decide +kernel)
private theorem s35933x0_2 : Sum (candidate 35933) 1 219 (-1385) := join (a:=1) (n:=192) (m:=27) (z:=(-603)) (w:=(-782)) s35933x0_1 s35933x1_2
private theorem p35933x0_1 : Sum (page 35933) 0 32 25642 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35933x1_2 : Sum (page 35933) 32 32 (-20673) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35933x0_2 : Sum (page 35933) 0 64 4969 := join (a:=0) (n:=32) (m:=32) (z:=25642) (w:=(-20673)) p35933x0_1 p35933x1_2
private theorem p35933x2_3 : Sum (page 35933) 64 32 (-26314) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35933x3_4 : Sum (page 35933) 96 28 28863 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35933x2_4 : Sum (page 35933) 64 60 2549 := join (a:=64) (n:=32) (m:=28) (z:=(-26314)) (w:=28863) p35933x2_3 p35933x3_4
private theorem p35933x0_4 : Sum (page 35933) 0 124 7518 := join (a:=0) (n:=64) (m:=60) (z:=4969) (w:=2549) p35933x0_2 p35933x2_4
private theorem r35933 : Mixed 35933 35934 := rect_one (certify (K:=219) (blocks:=124) (s:=(-1385)) (t:=7518) (by decide +kernel) s35933x0_2 p35933x0_4 (by decide +kernel))
private theorem g35933 : Mixed 35934 35951 := from_sparse (skip_interval (n:=17) (w:=0x201810ce020282006023f810a6020d8800a02) (by decide +kernel))
private theorem s35951x0_1 : Sum (candidate 35951) 1 192 (-509) := checked (by decide +kernel)
private theorem s35951x1_2 : Sum (candidate 35951) 193 27 (-793) := checked (by decide +kernel)
private theorem s35951x0_2 : Sum (candidate 35951) 1 219 (-1302) := join (a:=1) (n:=192) (m:=27) (z:=(-509)) (w:=(-793)) s35951x0_1 s35951x1_2
private theorem p35951x0_1 : Sum (page 35951) 0 32 25619 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35951x1_2 : Sum (page 35951) 32 32 (-20647) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35951x0_2 : Sum (page 35951) 0 64 4972 := join (a:=0) (n:=32) (m:=32) (z:=25619) (w:=(-20647)) p35951x0_1 p35951x1_2
private theorem p35951x2_3 : Sum (page 35951) 64 32 (-26349) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35951x3_4 : Sum (page 35951) 96 28 28812 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35951x2_4 : Sum (page 35951) 64 60 2463 := join (a:=64) (n:=32) (m:=28) (z:=(-26349)) (w:=28812) p35951x2_3 p35951x3_4
private theorem p35951x0_4 : Sum (page 35951) 0 124 7435 := join (a:=0) (n:=64) (m:=60) (z:=4972) (w:=2463) p35951x0_2 p35951x2_4
private theorem r35951 : Mixed 35951 35952 := rect_one (certify (K:=219) (blocks:=124) (s:=(-1302)) (t:=7435) (by decide +kernel) s35951x0_2 p35951x0_4 (by decide +kernel))
private theorem g35951 : Mixed 35952 35963 := from_sparse (skip_interval (n:=11) (w:=0x80608038085204048093a10) (by decide +kernel))
private theorem s35963x0_1 : Sum (candidate 35963) 1 192 (-432) := checked (by decide +kernel)
private theorem s35963x1_2 : Sum (candidate 35963) 193 26 (-861) := checked (by decide +kernel)
private theorem s35963x0_2 : Sum (candidate 35963) 1 218 (-1293) := join (a:=1) (n:=192) (m:=26) (z:=(-432)) (w:=(-861)) s35963x0_1 s35963x1_2
private theorem p35963x0_1 : Sum (page 35963) 0 32 25632 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35963x1_2 : Sum (page 35963) 32 32 (-20661) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35963x0_2 : Sum (page 35963) 0 64 4971 := join (a:=0) (n:=32) (m:=32) (z:=25632) (w:=(-20661)) p35963x0_1 p35963x1_2
private theorem p35963x2_3 : Sum (page 35963) 64 32 (-26380) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35963x3_4 : Sum (page 35963) 96 28 28807 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35963x2_4 : Sum (page 35963) 64 60 2427 := join (a:=64) (n:=32) (m:=28) (z:=(-26380)) (w:=28807) p35963x2_3 p35963x3_4
private theorem p35963x0_4 : Sum (page 35963) 0 124 7398 := join (a:=0) (n:=64) (m:=60) (z:=4971) (w:=2427) p35963x0_2 p35963x2_4
private theorem r35963 : Mixed 35963 35964 := rect_one (certify (K:=218) (blocks:=124) (s:=(-1293)) (t:=7398) (by decide +kernel) s35963x0_2 p35963x0_4 (by decide +kernel))
private theorem g35963 : Mixed 35964 35969 := from_sparse (skip_interval (n:=5) (w:=0x80018080a04) (by decide +kernel))
private theorem s35969x0_1 : Sum (candidate 35969) 1 192 (-440) := checked (by decide +kernel)
private theorem s35969x1_2 : Sum (candidate 35969) 193 26 (-888) := checked (by decide +kernel)
private theorem s35969x0_2 : Sum (candidate 35969) 1 218 (-1328) := join (a:=1) (n:=192) (m:=26) (z:=(-440)) (w:=(-888)) s35969x0_1 s35969x1_2
private theorem p35969x0_1 : Sum (page 35969) 0 32 25623 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35969x1_2 : Sum (page 35969) 32 32 (-20612) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35969x0_2 : Sum (page 35969) 0 64 5011 := join (a:=0) (n:=32) (m:=32) (z:=25623) (w:=(-20612)) p35969x0_1 p35969x1_2
private theorem p35969x2_3 : Sum (page 35969) 64 32 (-26416) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35969x3_4 : Sum (page 35969) 96 28 28838 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35969x2_4 : Sum (page 35969) 64 60 2422 := join (a:=64) (n:=32) (m:=28) (z:=(-26416)) (w:=28838) p35969x2_3 p35969x3_4
private theorem p35969x0_4 : Sum (page 35969) 0 124 7433 := join (a:=0) (n:=64) (m:=60) (z:=5011) (w:=2422) p35969x0_2 p35969x2_4
private theorem r35969 : Mixed 35969 35970 := rect_one (certify (K:=218) (blocks:=124) (s:=(-1328)) (t:=7433) (by decide +kernel) s35969x0_2 p35969x0_4 (by decide +kernel))
private theorem g35969 : Mixed 35970 35977 := from_sparse (skip_interval (n:=7) (w:=0x203202048101a02) (by decide +kernel))
private theorem s35977x0_1 : Sum (candidate 35977) 1 192 (-450) := checked (by decide +kernel)
private theorem s35977x1_2 : Sum (candidate 35977) 193 26 (-874) := checked (by decide +kernel)
private theorem s35977x0_2 : Sum (candidate 35977) 1 218 (-1324) := join (a:=1) (n:=192) (m:=26) (z:=(-450)) (w:=(-874)) s35977x0_1 s35977x1_2
private theorem p35977x0_1 : Sum (page 35977) 0 32 25568 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35977x1_2 : Sum (page 35977) 32 32 (-20579) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35977x0_2 : Sum (page 35977) 0 64 4989 := join (a:=0) (n:=32) (m:=32) (z:=25568) (w:=(-20579)) p35977x0_1 p35977x1_2
private theorem p35977x2_3 : Sum (page 35977) 64 32 (-26379) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35977x3_4 : Sum (page 35977) 96 28 28819 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35977x2_4 : Sum (page 35977) 64 60 2440 := join (a:=64) (n:=32) (m:=28) (z:=(-26379)) (w:=28819) p35977x2_3 p35977x3_4
private theorem p35977x0_4 : Sum (page 35977) 0 124 7429 := join (a:=0) (n:=64) (m:=60) (z:=4989) (w:=2440) p35977x0_2 p35977x2_4
private theorem r35977 : Mixed 35977 35978 := rect_one (certify (K:=218) (blocks:=124) (s:=(-1324)) (t:=7429) (by decide +kernel) s35977x0_2 p35977x0_4 (by decide +kernel))
private theorem g35977 : Mixed 35978 35983 := from_sparse (skip_interval (n:=5) (w:=0x2058100602) (by decide +kernel))
private theorem s35983x0_1 : Sum (candidate 35983) 1 192 (-511) := checked (by decide +kernel)
private theorem s35983x1_2 : Sum (candidate 35983) 193 26 (-843) := checked (by decide +kernel)
private theorem s35983x0_2 : Sum (candidate 35983) 1 218 (-1354) := join (a:=1) (n:=192) (m:=26) (z:=(-511)) (w:=(-843)) s35983x0_1 s35983x1_2
private theorem p35983x0_1 : Sum (page 35983) 0 32 25555 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35983x1_2 : Sum (page 35983) 32 32 (-20566) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35983x0_2 : Sum (page 35983) 0 64 4989 := join (a:=0) (n:=32) (m:=32) (z:=25555) (w:=(-20566)) p35983x0_1 p35983x1_2
private theorem p35983x2_3 : Sum (page 35983) 64 32 (-26322) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35983x3_4 : Sum (page 35983) 96 28 28792 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35983x2_4 : Sum (page 35983) 64 60 2470 := join (a:=64) (n:=32) (m:=28) (z:=(-26322)) (w:=28792) p35983x2_3 p35983x3_4
private theorem p35983x0_4 : Sum (page 35983) 0 124 7459 := join (a:=0) (n:=64) (m:=60) (z:=4989) (w:=2470) p35983x0_2 p35983x2_4
private theorem r35983 : Mixed 35983 35984 := rect_one (certify (K:=218) (blocks:=124) (s:=(-1354)) (t:=7459) (by decide +kernel) s35983x0_2 p35983x0_4 (by decide +kernel))
private theorem g35983 : Mixed 35984 35993 := from_sparse (skip_interval (n:=9) (w:=0x80d8082204038080610) (by decide +kernel))
private theorem s35993x0_1 : Sum (candidate 35993) 1 192 (-456) := checked (by decide +kernel)
private theorem s35993x1_2 : Sum (candidate 35993) 193 26 (-849) := checked (by decide +kernel)
private theorem s35993x0_2 : Sum (candidate 35993) 1 218 (-1305) := join (a:=1) (n:=192) (m:=26) (z:=(-456)) (w:=(-849)) s35993x0_1 s35993x1_2
private theorem p35993x0_1 : Sum (page 35993) 0 32 25618 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35993x1_2 : Sum (page 35993) 32 32 (-20649) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35993x0_2 : Sum (page 35993) 0 64 4969 := join (a:=0) (n:=32) (m:=32) (z:=25618) (w:=(-20649)) p35993x0_1 p35993x1_2
private theorem p35993x2_3 : Sum (page 35993) 64 32 (-26335) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35993x3_4 : Sum (page 35993) 96 28 28776 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35993x2_4 : Sum (page 35993) 64 60 2441 := join (a:=64) (n:=32) (m:=28) (z:=(-26335)) (w:=28776) p35993x2_3 p35993x3_4
private theorem p35993x0_4 : Sum (page 35993) 0 124 7410 := join (a:=0) (n:=64) (m:=60) (z:=4969) (w:=2441) p35993x0_2 p35993x2_4
private theorem r35993 : Mixed 35993 35994 := rect_one (certify (K:=218) (blocks:=124) (s:=(-1305)) (t:=7410) (by decide +kernel) s35993x0_2 p35993x0_4 (by decide +kernel))
private theorem g35993 : Mixed 35994 35999 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s35999x0_1 : Sum (candidate 35999) 1 192 (-408) := checked (by decide +kernel)
private theorem s35999x1_2 : Sum (candidate 35999) 193 26 (-861) := checked (by decide +kernel)
private theorem s35999x0_2 : Sum (candidate 35999) 1 218 (-1269) := join (a:=1) (n:=192) (m:=26) (z:=(-408)) (w:=(-861)) s35999x0_1 s35999x1_2
private theorem p35999x0_1 : Sum (page 35999) 0 32 25581 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35999x1_2 : Sum (page 35999) 32 32 (-20673) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35999x0_2 : Sum (page 35999) 0 64 4908 := join (a:=0) (n:=32) (m:=32) (z:=25581) (w:=(-20673)) p35999x0_1 p35999x1_2
private theorem p35999x2_3 : Sum (page 35999) 64 32 (-26321) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35999x3_4 : Sum (page 35999) 96 28 28787 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35999x2_4 : Sum (page 35999) 64 60 2466 := join (a:=64) (n:=32) (m:=28) (z:=(-26321)) (w:=28787) p35999x2_3 p35999x3_4
private theorem p35999x0_4 : Sum (page 35999) 0 124 7374 := join (a:=0) (n:=64) (m:=60) (z:=4908) (w:=2466) p35999x0_2 p35999x2_4
private theorem r35999 : Mixed 35999 36000 := rect_one (certify (K:=218) (blocks:=124) (s:=(-1269)) (t:=7374) (by decide +kernel) s35999x0_2 p35999x0_4 (by decide +kernel))
private theorem g35999 : Mixed 36000 36007 := from_sparse (skip_interval (n:=7) (w:=0x80a04018080e20) (by decide +kernel))
private theorem s36007x0_1 : Sum (candidate 36007) 1 192 (-473) := checked (by decide +kernel)
private theorem s36007x1_2 : Sum (candidate 36007) 193 26 (-843) := checked (by decide +kernel)
private theorem s36007x0_2 : Sum (candidate 36007) 1 218 (-1316) := join (a:=1) (n:=192) (m:=26) (z:=(-473)) (w:=(-843)) s36007x0_1 s36007x1_2
private theorem p36007x0_1 : Sum (page 36007) 0 32 25576 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36007x1_2 : Sum (page 36007) 32 32 (-20600) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36007x0_2 : Sum (page 36007) 0 64 4976 := join (a:=0) (n:=32) (m:=32) (z:=25576) (w:=(-20600)) p36007x0_1 p36007x1_2
private theorem p36007x2_3 : Sum (page 36007) 64 32 (-26305) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36007x3_4 : Sum (page 36007) 96 28 28750 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36007x2_4 : Sum (page 36007) 64 60 2445 := join (a:=64) (n:=32) (m:=28) (z:=(-26305)) (w:=28750) p36007x2_3 p36007x3_4
private theorem p36007x0_4 : Sum (page 36007) 0 124 7421 := join (a:=0) (n:=64) (m:=60) (z:=4976) (w:=2445) p36007x0_2 p36007x2_4
private theorem r36007 : Mixed 36007 36008 := rect_one (certify (K:=218) (blocks:=124) (s:=(-1316)) (t:=7421) (by decide +kernel) s36007x0_2 p36007x0_4 (by decide +kernel))
private theorem g36007 : Mixed 36008 36011 := from_sparse (skip_interval (n:=3) (w:=0x81208) (by decide +kernel))
private theorem s36011x0_1 : Sum (candidate 36011) 1 192 (-547) := checked (by decide +kernel)
private theorem s36011x1_2 : Sum (candidate 36011) 193 26 (-823) := checked (by decide +kernel)
private theorem s36011x0_2 : Sum (candidate 36011) 1 218 (-1370) := join (a:=1) (n:=192) (m:=26) (z:=(-547)) (w:=(-823)) s36011x0_1 s36011x1_2
private theorem p36011x0_1 : Sum (page 36011) 0 32 25587 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36011x1_2 : Sum (page 36011) 32 32 (-20644) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36011x0_2 : Sum (page 36011) 0 64 4943 := join (a:=0) (n:=32) (m:=32) (z:=25587) (w:=(-20644)) p36011x0_1 p36011x1_2
private theorem p36011x2_3 : Sum (page 36011) 64 32 (-26266) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36011x3_4 : Sum (page 36011) 96 28 28798 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36011x2_4 : Sum (page 36011) 64 60 2532 := join (a:=64) (n:=32) (m:=28) (z:=(-26266)) (w:=28798) p36011x2_3 p36011x3_4
private theorem p36011x0_4 : Sum (page 36011) 0 124 7475 := join (a:=0) (n:=64) (m:=60) (z:=4943) (w:=2532) p36011x0_2 p36011x2_4
private theorem r36011 : Mixed 36011 36012 := rect_one (certify (K:=218) (blocks:=124) (s:=(-1370)) (t:=7475) (by decide +kernel) s36011x0_2 p36011x0_4 (by decide +kernel))
private theorem g36011 : Mixed 36012 36013 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s36013x0_1 : Sum (candidate 36013) 1 192 (-602) := checked (by decide +kernel)
private theorem s36013x1_2 : Sum (candidate 36013) 193 26 (-830) := checked (by decide +kernel)
private theorem s36013x0_2 : Sum (candidate 36013) 1 218 (-1432) := join (a:=1) (n:=192) (m:=26) (z:=(-602)) (w:=(-830)) s36013x0_1 s36013x1_2
private theorem p36013x0_1 : Sum (page 36013) 0 32 25606 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36013x1_2 : Sum (page 36013) 32 32 (-20586) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36013x0_2 : Sum (page 36013) 0 64 5020 := join (a:=0) (n:=32) (m:=32) (z:=25606) (w:=(-20586)) p36013x0_1 p36013x1_2
private theorem p36013x2_3 : Sum (page 36013) 64 32 (-26262) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36013x3_4 : Sum (page 36013) 96 28 28779 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36013x2_4 : Sum (page 36013) 64 60 2517 := join (a:=64) (n:=32) (m:=28) (z:=(-26262)) (w:=28779) p36013x2_3 p36013x3_4
private theorem p36013x0_4 : Sum (page 36013) 0 124 7537 := join (a:=0) (n:=64) (m:=60) (z:=5020) (w:=2517) p36013x0_2 p36013x2_4
private theorem r36013 : Mixed 36013 36014 := rect_one (certify (K:=218) (blocks:=124) (s:=(-1432)) (t:=7537) (by decide +kernel) s36013x0_2 p36013x0_4 (by decide +kernel))
private theorem g36013 : Mixed 36014 36017 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s36017x0_1 : Sum (candidate 36017) 1 192 (-583) := checked (by decide +kernel)
private theorem s36017x1_2 : Sum (candidate 36017) 193 26 (-828) := checked (by decide +kernel)
private theorem s36017x0_2 : Sum (candidate 36017) 1 218 (-1411) := join (a:=1) (n:=192) (m:=26) (z:=(-583)) (w:=(-828)) s36017x0_1 s36017x1_2
private theorem p36017x0_1 : Sum (page 36017) 0 32 25548 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36017x1_2 : Sum (page 36017) 32 32 (-20599) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36017x0_2 : Sum (page 36017) 0 64 4949 := join (a:=0) (n:=32) (m:=32) (z:=25548) (w:=(-20599)) p36017x0_1 p36017x1_2
private theorem p36017x2_3 : Sum (page 36017) 64 32 (-26228) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36017x3_4 : Sum (page 36017) 96 28 28795 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36017x2_4 : Sum (page 36017) 64 60 2567 := join (a:=64) (n:=32) (m:=28) (z:=(-26228)) (w:=28795) p36017x2_3 p36017x3_4
private theorem p36017x0_4 : Sum (page 36017) 0 124 7516 := join (a:=0) (n:=64) (m:=60) (z:=4949) (w:=2567) p36017x0_2 p36017x2_4
private theorem r36017 : Mixed 36017 36018 := rect_one (certify (K:=218) (blocks:=124) (s:=(-1411)) (t:=7516) (by decide +kernel) s36017x0_2 p36017x0_4 (by decide +kernel))
private theorem g36017 : Mixed 36018 36037 := from_sparse (skip_interval (n:=19) (w:=0x100a020190112020381012020c8201a02018116a02) (by decide +kernel))
private theorem s36037x0_1 : Sum (candidate 36037) 1 192 (-652) := checked (by decide +kernel)
private theorem s36037x1_2 : Sum (candidate 36037) 193 26 (-793) := checked (by decide +kernel)
private theorem s36037x0_2 : Sum (candidate 36037) 1 218 (-1445) := join (a:=1) (n:=192) (m:=26) (z:=(-652)) (w:=(-793)) s36037x0_1 s36037x1_2
private theorem p36037x0_1 : Sum (page 36037) 0 32 25581 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36037x1_2 : Sum (page 36037) 32 32 (-20572) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36037x0_2 : Sum (page 36037) 0 64 5009 := join (a:=0) (n:=32) (m:=32) (z:=25581) (w:=(-20572)) p36037x0_1 p36037x1_2
private theorem p36037x2_3 : Sum (page 36037) 64 32 (-26233) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36037x3_4 : Sum (page 36037) 96 28 28774 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36037x2_4 : Sum (page 36037) 64 60 2541 := join (a:=64) (n:=32) (m:=28) (z:=(-26233)) (w:=28774) p36037x2_3 p36037x3_4
private theorem p36037x0_4 : Sum (page 36037) 0 124 7550 := join (a:=0) (n:=64) (m:=60) (z:=5009) (w:=2541) p36037x0_2 p36037x2_4
private theorem r36037 : Mixed 36037 36038 := rect_one (certify (K:=218) (blocks:=124) (s:=(-1445)) (t:=7550) (by decide +kernel) s36037x0_2 p36037x0_4 (by decide +kernel))
private theorem g36037 : Mixed 36038 36061 := from_sparse (skip_interval (n:=23) (w:=0x10d602018200a020f8100602068401602288100e020b8200602) (by decide +kernel))
private theorem s36061x0_1 : Sum (candidate 36061) 1 192 (-484) := checked (by decide +kernel)
private theorem s36061x1_2 : Sum (candidate 36061) 193 26 (-779) := checked (by decide +kernel)
private theorem s36061x0_2 : Sum (candidate 36061) 1 218 (-1263) := join (a:=1) (n:=192) (m:=26) (z:=(-484)) (w:=(-779)) s36061x0_1 s36061x1_2
private theorem p36061x0_1 : Sum (page 36061) 0 32 25503 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36061x1_2 : Sum (page 36061) 32 32 (-20649) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36061x0_2 : Sum (page 36061) 0 64 4854 := join (a:=0) (n:=32) (m:=32) (z:=25503) (w:=(-20649)) p36061x0_1 p36061x1_2
private theorem p36061x2_3 : Sum (page 36061) 64 32 (-26275) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36061x3_4 : Sum (page 36061) 96 28 28789 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36061x2_4 : Sum (page 36061) 64 60 2514 := join (a:=64) (n:=32) (m:=28) (z:=(-26275)) (w:=28789) p36061x2_3 p36061x3_4
private theorem p36061x0_4 : Sum (page 36061) 0 124 7368 := join (a:=0) (n:=64) (m:=60) (z:=4854) (w:=2514) p36061x0_2 p36061x2_4
private theorem r36061 : Mixed 36061 36062 := rect_one (certify (K:=218) (blocks:=124) (s:=(-1263)) (t:=7368) (by decide +kernel) s36061x0_2 p36061x0_4 (by decide +kernel))
private theorem g36061 : Mixed 36062 36067 := from_sparse (skip_interval (n:=5) (w:=0x2028801202) (by decide +kernel))
private theorem s36067x0_1 : Sum (candidate 36067) 1 192 (-426) := checked (by decide +kernel)
private theorem s36067x1_2 : Sum (candidate 36067) 193 26 (-795) := checked (by decide +kernel)
private theorem s36067x0_2 : Sum (candidate 36067) 1 218 (-1221) := join (a:=1) (n:=192) (m:=26) (z:=(-426)) (w:=(-795)) s36067x0_1 s36067x1_2
private theorem p36067x0_1 : Sum (page 36067) 0 32 25554 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36067x1_2 : Sum (page 36067) 32 32 (-20706) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36067x0_2 : Sum (page 36067) 0 64 4848 := join (a:=0) (n:=32) (m:=32) (z:=25554) (w:=(-20706)) p36067x0_1 p36067x1_2
private theorem p36067x2_3 : Sum (page 36067) 64 32 (-26310) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36067x3_4 : Sum (page 36067) 96 28 28788 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36067x2_4 : Sum (page 36067) 64 60 2478 := join (a:=64) (n:=32) (m:=28) (z:=(-26310)) (w:=28788) p36067x2_3 p36067x3_4
private theorem p36067x0_4 : Sum (page 36067) 0 124 7326 := join (a:=0) (n:=64) (m:=60) (z:=4848) (w:=2478) p36067x0_2 p36067x2_4
private theorem r36067 : Mixed 36067 36068 := rect_one (certify (K:=218) (blocks:=124) (s:=(-1221)) (t:=7326) (by decide +kernel) s36067x0_2 p36067x0_4 (by decide +kernel))
private theorem g36067 : Mixed 36068 36073 := from_sparse (skip_interval (n:=5) (w:=0x8038080604) (by decide +kernel))
private theorem s36073x0_1 : Sum (candidate 36073) 1 192 (-481) := checked (by decide +kernel)
private theorem s36073x1_2 : Sum (candidate 36073) 193 26 (-785) := checked (by decide +kernel)
private theorem s36073x0_2 : Sum (candidate 36073) 1 218 (-1266) := join (a:=1) (n:=192) (m:=26) (z:=(-481)) (w:=(-785)) s36073x0_1 s36073x1_2
private theorem p36073x0_1 : Sum (page 36073) 0 32 25556 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36073x1_2 : Sum (page 36073) 32 32 (-20672) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36073x0_2 : Sum (page 36073) 0 64 4884 := join (a:=0) (n:=32) (m:=32) (z:=25556) (w:=(-20672)) p36073x0_1 p36073x1_2
private theorem p36073x2_3 : Sum (page 36073) 64 32 (-26295) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36073x3_4 : Sum (page 36073) 96 28 28782 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36073x2_4 : Sum (page 36073) 64 60 2487 := join (a:=64) (n:=32) (m:=28) (z:=(-26295)) (w:=28782) p36073x2_3 p36073x3_4
private theorem p36073x0_4 : Sum (page 36073) 0 124 7371 := join (a:=0) (n:=64) (m:=60) (z:=4884) (w:=2487) p36073x0_2 p36073x2_4
private theorem r36073 : Mixed 36073 36074 := rect_one (certify (K:=218) (blocks:=124) (s:=(-1266)) (t:=7371) (by decide +kernel) s36073x0_2 p36073x0_4 (by decide +kernel))
private theorem g36073 : Mixed 36074 36083 := from_sparse (skip_interval (n:=9) (w:=0x204840da02158100602) (by decide +kernel))
private theorem s36083x0_1 : Sum (candidate 36083) 1 192 (-519) := checked (by decide +kernel)
private theorem s36083x1_2 : Sum (candidate 36083) 193 26 (-789) := checked (by decide +kernel)
private theorem s36083x0_2 : Sum (candidate 36083) 1 218 (-1308) := join (a:=1) (n:=192) (m:=26) (z:=(-519)) (w:=(-789)) s36083x0_1 s36083x1_2
private theorem p36083x0_1 : Sum (page 36083) 0 32 25534 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36083x1_2 : Sum (page 36083) 32 32 (-20556) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36083x0_2 : Sum (page 36083) 0 64 4978 := join (a:=0) (n:=32) (m:=32) (z:=25534) (w:=(-20556)) p36083x0_1 p36083x1_2
private theorem p36083x2_3 : Sum (page 36083) 64 32 (-26309) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36083x3_4 : Sum (page 36083) 96 28 28744 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36083x2_4 : Sum (page 36083) 64 60 2435 := join (a:=64) (n:=32) (m:=28) (z:=(-26309)) (w:=28744) p36083x2_3 p36083x3_4
private theorem p36083x0_4 : Sum (page 36083) 0 124 7413 := join (a:=0) (n:=64) (m:=60) (z:=4978) (w:=2435) p36083x0_2 p36083x2_4
private theorem r36083 : Mixed 36083 36084 := rect_one (certify (K:=218) (blocks:=124) (s:=(-1308)) (t:=7413) (by decide +kernel) s36083x0_2 p36083x0_4 (by decide +kernel))
private theorem g36083 : Mixed 36084 36097 := from_sparse (skip_interval (n:=13) (w:=0x8d028080604058092e08018080a04) (by decide +kernel))
private theorem s36097x0_1 : Sum (candidate 36097) 1 192 (-554) := checked (by decide +kernel)
private theorem s36097x1_2 : Sum (candidate 36097) 193 26 (-775) := checked (by decide +kernel)
private theorem s36097x0_2 : Sum (candidate 36097) 1 218 (-1329) := join (a:=1) (n:=192) (m:=26) (z:=(-554)) (w:=(-775)) s36097x0_1 s36097x1_2
private theorem p36097x0_1 : Sum (page 36097) 0 32 25526 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36097x1_2 : Sum (page 36097) 32 32 (-20457) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36097x0_2 : Sum (page 36097) 0 64 5069 := join (a:=0) (n:=32) (m:=32) (z:=25526) (w:=(-20457)) p36097x0_1 p36097x1_2
private theorem p36097x2_3 : Sum (page 36097) 64 32 (-26294) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36097x3_4 : Sum (page 36097) 96 28 28659 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36097x2_4 : Sum (page 36097) 64 60 2365 := join (a:=64) (n:=32) (m:=28) (z:=(-26294)) (w:=28659) p36097x2_3 p36097x3_4
private theorem p36097x0_4 : Sum (page 36097) 0 124 7434 := join (a:=0) (n:=64) (m:=60) (z:=5069) (w:=2365) p36097x0_2 p36097x2_4
private theorem r36097 : Mixed 36097 36098 := rect_one (certify (K:=218) (blocks:=124) (s:=(-1329)) (t:=7434) (by decide +kernel) s36097x0_2 p36097x0_4 (by decide +kernel))
private theorem g36097 : Mixed 36098 36107 := from_sparse (skip_interval (n:=9) (w:=0x2018209e02068103602) (by decide +kernel))
private theorem s36107x0_1 : Sum (candidate 36107) 1 192 (-556) := checked (by decide +kernel)
private theorem s36107x1_2 : Sum (candidate 36107) 193 26 (-734) := checked (by decide +kernel)
private theorem s36107x0_2 : Sum (candidate 36107) 1 218 (-1290) := join (a:=1) (n:=192) (m:=26) (z:=(-556)) (w:=(-734)) s36107x0_1 s36107x1_2
private theorem p36107x0_1 : Sum (page 36107) 0 32 25488 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36107x1_2 : Sum (page 36107) 32 32 (-20547) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36107x0_2 : Sum (page 36107) 0 64 4941 := join (a:=0) (n:=32) (m:=32) (z:=25488) (w:=(-20547)) p36107x0_1 p36107x1_2
private theorem p36107x2_3 : Sum (page 36107) 64 32 (-26229) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36107x3_4 : Sum (page 36107) 96 28 28683 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36107x2_4 : Sum (page 36107) 64 60 2454 := join (a:=64) (n:=32) (m:=28) (z:=(-26229)) (w:=28683) p36107x2_3 p36107x3_4
private theorem p36107x0_4 : Sum (page 36107) 0 124 7395 := join (a:=0) (n:=64) (m:=60) (z:=4941) (w:=2454) p36107x0_2 p36107x2_4
private theorem r36107 : Mixed 36107 36108 := rect_one (certify (K:=218) (blocks:=124) (s:=(-1290)) (t:=7395) (by decide +kernel) s36107x0_2 p36107x0_4 (by decide +kernel))
private theorem g36107 : Mixed 36108 36109 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s36109x0_1 : Sum (candidate 36109) 1 192 (-552) := checked (by decide +kernel)
private theorem s36109x1_2 : Sum (candidate 36109) 193 26 (-733) := checked (by decide +kernel)
private theorem s36109x0_2 : Sum (candidate 36109) 1 218 (-1285) := join (a:=1) (n:=192) (m:=26) (z:=(-552)) (w:=(-733)) s36109x0_1 s36109x1_2
private theorem p36109x0_1 : Sum (page 36109) 0 32 25468 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36109x1_2 : Sum (page 36109) 32 32 (-20554) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36109x0_2 : Sum (page 36109) 0 64 4914 := join (a:=0) (n:=32) (m:=32) (z:=25468) (w:=(-20554)) p36109x0_1 p36109x1_2
private theorem p36109x2_3 : Sum (page 36109) 64 32 (-26206) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36109x3_4 : Sum (page 36109) 96 28 28682 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36109x2_4 : Sum (page 36109) 64 60 2476 := join (a:=64) (n:=32) (m:=28) (z:=(-26206)) (w:=28682) p36109x2_3 p36109x3_4
private theorem p36109x0_4 : Sum (page 36109) 0 124 7390 := join (a:=0) (n:=64) (m:=60) (z:=4914) (w:=2476) p36109x0_2 p36109x2_4
private theorem r36109 : Mixed 36109 36110 := rect_one (certify (K:=218) (blocks:=124) (s:=(-1285)) (t:=7390) (by decide +kernel) s36109x0_2 p36109x0_4 (by decide +kernel))
private theorem g36109 : Mixed 36110 36131 := from_sparse (skip_interval (n:=21) (w:=0x2018800e023e8100602148202602048100a02188400602) (by decide +kernel))
private theorem s36131x0_1 : Sum (candidate 36131) 1 192 (-499) := checked (by decide +kernel)
private theorem s36131x1_2 : Sum (candidate 36131) 193 25 (-810) := checked (by decide +kernel)
private theorem s36131x0_2 : Sum (candidate 36131) 1 217 (-1309) := join (a:=1) (n:=192) (m:=25) (z:=(-499)) (w:=(-810)) s36131x0_1 s36131x1_2
private theorem p36131x0_1 : Sum (page 36131) 0 32 25461 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36131x1_2 : Sum (page 36131) 32 32 (-20586) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36131x0_2 : Sum (page 36131) 0 64 4875 := join (a:=0) (n:=32) (m:=32) (z:=25461) (w:=(-20586)) p36131x0_1 p36131x1_2
private theorem p36131x2_3 : Sum (page 36131) 64 32 (-26166) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36131x3_4 : Sum (page 36131) 96 28 28677 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36131x2_4 : Sum (page 36131) 64 60 2511 := join (a:=64) (n:=32) (m:=28) (z:=(-26166)) (w:=28677) p36131x2_3 p36131x3_4
private theorem p36131x0_4 : Sum (page 36131) 0 124 7386 := join (a:=0) (n:=64) (m:=60) (z:=4875) (w:=2511) p36131x0_2 p36131x2_4
private theorem r36131 : Mixed 36131 36132 := rect_one (certify (K:=217) (blocks:=124) (s:=(-1309)) (t:=7386) (by decide +kernel) s36131x0_2 p36131x0_4 (by decide +kernel))
private theorem g36131 : Mixed 36132 36137 := from_sparse (skip_interval (n:=5) (w:=0x8048082e04) (by decide +kernel))
private theorem s36137x0_1 : Sum (candidate 36137) 1 192 (-581) := checked (by decide +kernel)
private theorem s36137x1_2 : Sum (candidate 36137) 193 25 (-817) := checked (by decide +kernel)
private theorem s36137x0_2 : Sum (candidate 36137) 1 217 (-1398) := join (a:=1) (n:=192) (m:=25) (z:=(-581)) (w:=(-817)) s36137x0_1 s36137x1_2
private theorem p36137x0_1 : Sum (page 36137) 0 32 25453 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36137x1_2 : Sum (page 36137) 32 32 (-20523) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36137x0_2 : Sum (page 36137) 0 64 4930 := join (a:=0) (n:=32) (m:=32) (z:=25453) (w:=(-20523)) p36137x0_1 p36137x1_2
private theorem p36137x2_3 : Sum (page 36137) 64 32 (-26153) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36137x3_4 : Sum (page 36137) 96 28 28698 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36137x2_4 : Sum (page 36137) 64 60 2545 := join (a:=64) (n:=32) (m:=28) (z:=(-26153)) (w:=28698) p36137x2_3 p36137x3_4
private theorem p36137x0_4 : Sum (page 36137) 0 124 7475 := join (a:=0) (n:=64) (m:=60) (z:=4930) (w:=2545) p36137x0_2 p36137x2_4
private theorem r36137 : Mixed 36137 36138 := rect_one (certify (K:=217) (blocks:=124) (s:=(-1398)) (t:=7475) (by decide +kernel) s36137x0_2 p36137x0_4 (by decide +kernel))
private theorem g36137 : Mixed 36138 36151 := from_sparse (skip_interval (n:=13) (w:=0x2128100602028405e02018108e02) (by decide +kernel))
private theorem s36151x0_1 : Sum (candidate 36151) 1 192 (-597) := checked (by decide +kernel)
private theorem s36151x1_2 : Sum (candidate 36151) 193 25 (-820) := checked (by decide +kernel)
private theorem s36151x0_2 : Sum (candidate 36151) 1 217 (-1417) := join (a:=1) (n:=192) (m:=25) (z:=(-597)) (w:=(-820)) s36151x0_1 s36151x1_2
private theorem p36151x0_1 : Sum (page 36151) 0 32 25466 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36151x1_2 : Sum (page 36151) 32 32 (-20496) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36151x0_2 : Sum (page 36151) 0 64 4970 := join (a:=0) (n:=32) (m:=32) (z:=25466) (w:=(-20496)) p36151x0_1 p36151x1_2
private theorem p36151x2_3 : Sum (page 36151) 64 32 (-26167) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36151x3_4 : Sum (page 36151) 96 28 28691 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36151x2_4 : Sum (page 36151) 64 60 2524 := join (a:=64) (n:=32) (m:=28) (z:=(-26167)) (w:=28691) p36151x2_3 p36151x3_4
private theorem p36151x0_4 : Sum (page 36151) 0 124 7494 := join (a:=0) (n:=64) (m:=60) (z:=4970) (w:=2524) p36151x0_2 p36151x2_4
private theorem r36151 : Mixed 36151 36152 := rect_one (certify (K:=217) (blocks:=124) (s:=(-1417)) (t:=7494) (by decide +kernel) s36151x0_2 p36151x0_4 (by decide +kernel))
private theorem g36151 : Mixed 36152 36161 := from_sparse (skip_interval (n:=9) (w:=0x40018081604028083608) (by decide +kernel))
private theorem s36161x0_1 : Sum (candidate 36161) 1 192 (-526) := checked (by decide +kernel)
private theorem s36161x1_2 : Sum (candidate 36161) 193 25 (-826) := checked (by decide +kernel)
private theorem s36161x0_2 : Sum (candidate 36161) 1 217 (-1352) := join (a:=1) (n:=192) (m:=25) (z:=(-526)) (w:=(-826)) s36161x0_1 s36161x1_2
private theorem p36161x0_1 : Sum (page 36161) 0 32 25504 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36161x1_2 : Sum (page 36161) 32 32 (-20571) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36161x0_2 : Sum (page 36161) 0 64 4933 := join (a:=0) (n:=32) (m:=32) (z:=25504) (w:=(-20571)) p36161x0_1 p36161x1_2
private theorem p36161x2_3 : Sum (page 36161) 64 32 (-26180) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36161x3_4 : Sum (page 36161) 96 28 28676 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36161x2_4 : Sum (page 36161) 64 60 2496 := join (a:=64) (n:=32) (m:=28) (z:=(-26180)) (w:=28676) p36161x2_3 p36161x3_4
private theorem p36161x0_4 : Sum (page 36161) 0 124 7429 := join (a:=0) (n:=64) (m:=60) (z:=4933) (w:=2496) p36161x0_2 p36161x2_4
private theorem r36161 : Mixed 36161 36162 := rect_one (certify (K:=217) (blocks:=124) (s:=(-1352)) (t:=7429) (by decide +kernel) s36161x0_2 p36161x0_4 (by decide +kernel))
private theorem g36161 : Mixed 36162 36187 := from_sparse (skip_interval (n:=25) (w:=0x202820060230810f2020184032021e8101202038207602018105602) (by decide +kernel))
private theorem s36187x0_1 : Sum (candidate 36187) 1 192 (-454) := checked (by decide +kernel)
private theorem s36187x1_2 : Sum (candidate 36187) 193 25 (-784) := checked (by decide +kernel)
private theorem s36187x0_2 : Sum (candidate 36187) 1 217 (-1238) := join (a:=1) (n:=192) (m:=25) (z:=(-454)) (w:=(-784)) s36187x0_1 s36187x1_2
private theorem p36187x0_1 : Sum (page 36187) 0 32 25453 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36187x1_2 : Sum (page 36187) 32 32 (-20497) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36187x0_2 : Sum (page 36187) 0 64 4956 := join (a:=0) (n:=32) (m:=32) (z:=25453) (w:=(-20497)) p36187x0_1 p36187x1_2
private theorem p36187x2_3 : Sum (page 36187) 64 32 (-26237) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36187x3_4 : Sum (page 36187) 96 28 28596 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36187x2_4 : Sum (page 36187) 64 60 2359 := join (a:=64) (n:=32) (m:=28) (z:=(-26237)) (w:=28596) p36187x2_3 p36187x3_4
private theorem p36187x0_4 : Sum (page 36187) 0 124 7315 := join (a:=0) (n:=64) (m:=60) (z:=4956) (w:=2359) p36187x0_2 p36187x2_4
private theorem r36187 : Mixed 36187 36188 := rect_one (certify (K:=217) (blocks:=124) (s:=(-1238)) (t:=7315) (by decide +kernel) s36187x0_2 p36187x0_4 (by decide +kernel))
private theorem g36187 : Mixed 36188 36191 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s36191x0_1 : Sum (candidate 36191) 1 192 (-466) := checked (by decide +kernel)
private theorem s36191x1_2 : Sum (candidate 36191) 193 25 (-778) := checked (by decide +kernel)
private theorem s36191x0_2 : Sum (candidate 36191) 1 217 (-1244) := join (a:=1) (n:=192) (m:=25) (z:=(-466)) (w:=(-778)) s36191x0_1 s36191x1_2
private theorem p36191x0_1 : Sum (page 36191) 0 32 25495 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36191x1_2 : Sum (page 36191) 32 32 (-20554) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36191x0_2 : Sum (page 36191) 0 64 4941 := join (a:=0) (n:=32) (m:=32) (z:=25495) (w:=(-20554)) p36191x0_1 p36191x1_2
private theorem p36191x2_3 : Sum (page 36191) 64 32 (-26208) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36191x3_4 : Sum (page 36191) 96 28 28588 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36191x2_4 : Sum (page 36191) 64 60 2380 := join (a:=64) (n:=32) (m:=28) (z:=(-26208)) (w:=28588) p36191x2_3 p36191x3_4
private theorem p36191x0_4 : Sum (page 36191) 0 124 7321 := join (a:=0) (n:=64) (m:=60) (z:=4941) (w:=2380) p36191x0_2 p36191x2_4
private theorem r36191 : Mixed 36191 36192 := rect_one (certify (K:=217) (blocks:=124) (s:=(-1244)) (t:=7321) (by decide +kernel) s36191x0_2 p36191x0_4 (by decide +kernel))
private theorem g36191 : Mixed 36192 36209 := from_sparse (skip_interval (n:=17) (w:=0x104a8080a041480806081a8080e04018082220) (by decide +kernel))
private theorem s36209x0_1 : Sum (candidate 36209) 1 192 (-524) := checked (by decide +kernel)
private theorem s36209x1_2 : Sum (candidate 36209) 193 25 (-732) := checked (by decide +kernel)
private theorem s36209x0_2 : Sum (candidate 36209) 1 217 (-1256) := join (a:=1) (n:=192) (m:=25) (z:=(-524)) (w:=(-732)) s36209x0_1 s36209x1_2
private theorem p36209x0_1 : Sum (page 36209) 0 32 25371 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36209x1_2 : Sum (page 36209) 32 32 (-20529) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36209x0_2 : Sum (page 36209) 0 64 4842 := join (a:=0) (n:=32) (m:=32) (z:=25371) (w:=(-20529)) p36209x0_1 p36209x1_2
private theorem p36209x2_3 : Sum (page 36209) 64 32 (-26170) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36209x3_4 : Sum (page 36209) 96 28 28661 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36209x2_4 : Sum (page 36209) 64 60 2491 := join (a:=64) (n:=32) (m:=28) (z:=(-26170)) (w:=28661) p36209x2_3 p36209x3_4
private theorem p36209x0_4 : Sum (page 36209) 0 124 7333 := join (a:=0) (n:=64) (m:=60) (z:=4842) (w:=2491) p36209x0_2 p36209x2_4
private theorem r36209 : Mixed 36209 36210 := rect_one (certify (K:=217) (blocks:=124) (s:=(-1256)) (t:=7333) (by decide +kernel) s36209x0_2 p36209x0_4 (by decide +kernel))
private theorem g36209 : Mixed 36210 36217 := from_sparse (skip_interval (n:=7) (w:=0x200a02018106202) (by decide +kernel))
private theorem s36217x0_1 : Sum (candidate 36217) 1 192 (-607) := checked (by decide +kernel)
private theorem s36217x1_2 : Sum (candidate 36217) 193 25 (-709) := checked (by decide +kernel)
private theorem s36217x0_2 : Sum (candidate 36217) 1 217 (-1316) := join (a:=1) (n:=192) (m:=25) (z:=(-607)) (w:=(-709)) s36217x0_1 s36217x1_2
private theorem p36217x0_1 : Sum (page 36217) 0 32 25434 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36217x1_2 : Sum (page 36217) 32 32 (-20541) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36217x0_2 : Sum (page 36217) 0 64 4893 := join (a:=0) (n:=32) (m:=32) (z:=25434) (w:=(-20541)) p36217x0_1 p36217x1_2
private theorem p36217x2_3 : Sum (page 36217) 64 32 (-26158) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36217x3_4 : Sum (page 36217) 96 28 28658 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36217x2_4 : Sum (page 36217) 64 60 2500 := join (a:=64) (n:=32) (m:=28) (z:=(-26158)) (w:=28658) p36217x2_3 p36217x3_4
private theorem p36217x0_4 : Sum (page 36217) 0 124 7393 := join (a:=0) (n:=64) (m:=60) (z:=4893) (w:=2500) p36217x0_2 p36217x2_4
private theorem r36217 : Mixed 36217 36218 := rect_one (certify (K:=217) (blocks:=124) (s:=(-1316)) (t:=7393) (by decide +kernel) s36217x0_2 p36217x0_4 (by decide +kernel))
private theorem g36217 : Mixed 36218 36229 := from_sparse (skip_interval (n:=11) (w:=0x10220204a0016020e8100602) (by decide +kernel))
private theorem s36229x0_1 : Sum (candidate 36229) 1 192 (-724) := checked (by decide +kernel)
private theorem s36229x1_2 : Sum (candidate 36229) 193 25 (-726) := checked (by decide +kernel)
private theorem s36229x0_2 : Sum (candidate 36229) 1 217 (-1450) := join (a:=1) (n:=192) (m:=25) (z:=(-724)) (w:=(-726)) s36229x0_1 s36229x1_2
private theorem p36229x0_1 : Sum (page 36229) 0 32 25453 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36229x1_2 : Sum (page 36229) 32 32 (-20455) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36229x0_2 : Sum (page 36229) 0 64 4998 := join (a:=0) (n:=32) (m:=32) (z:=25453) (w:=(-20455)) p36229x0_1 p36229x1_2
private theorem p36229x2_3 : Sum (page 36229) 64 32 (-26110) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36229x3_4 : Sum (page 36229) 96 28 28639 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36229x2_4 : Sum (page 36229) 64 60 2529 := join (a:=64) (n:=32) (m:=28) (z:=(-26110)) (w:=28639) p36229x2_3 p36229x3_4
private theorem p36229x0_4 : Sum (page 36229) 0 124 7527 := join (a:=0) (n:=64) (m:=60) (z:=4998) (w:=2529) p36229x0_2 p36229x2_4
private theorem r36229 : Mixed 36229 36230 := rect_one (certify (K:=217) (blocks:=124) (s:=(-1450)) (t:=7527) (by decide +kernel) s36229x0_2 p36229x0_4 (by decide +kernel))
private theorem g36229 : Mixed 36230 36241 := from_sparse (skip_interval (n:=11) (w:=0x400e02018100a02098200602) (by decide +kernel))
private theorem s36241x0_1 : Sum (candidate 36241) 1 192 (-668) := checked (by decide +kernel)
private theorem s36241x1_2 : Sum (candidate 36241) 193 25 (-741) := checked (by decide +kernel)
private theorem s36241x0_2 : Sum (candidate 36241) 1 217 (-1409) := join (a:=1) (n:=192) (m:=25) (z:=(-668)) (w:=(-741)) s36241x0_1 s36241x1_2
private theorem p36241x0_1 : Sum (page 36241) 0 32 25389 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36241x1_2 : Sum (page 36241) 32 32 (-20399) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36241x0_2 : Sum (page 36241) 0 64 4990 := join (a:=0) (n:=32) (m:=32) (z:=25389) (w:=(-20399)) p36241x0_1 p36241x1_2
private theorem p36241x2_3 : Sum (page 36241) 64 32 (-26089) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36241x3_4 : Sum (page 36241) 96 28 28585 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36241x2_4 : Sum (page 36241) 64 60 2496 := join (a:=64) (n:=32) (m:=28) (z:=(-26089)) (w:=28585) p36241x2_3 p36241x3_4
private theorem p36241x0_4 : Sum (page 36241) 0 124 7486 := join (a:=0) (n:=64) (m:=60) (z:=4990) (w:=2496) p36241x0_2 p36241x2_4
private theorem r36241 : Mixed 36241 36242 := rect_one (certify (K:=217) (blocks:=124) (s:=(-1409)) (t:=7486) (by decide +kernel) s36241x0_2 p36241x0_4 (by decide +kernel))
private theorem g36241 : Mixed 36242 36251 := from_sparse (skip_interval (n:=9) (w:=0x2018208602028101202) (by decide +kernel))
private theorem s36251x0_1 : Sum (candidate 36251) 1 192 (-569) := checked (by decide +kernel)
private theorem s36251x1_2 : Sum (candidate 36251) 193 25 (-723) := checked (by decide +kernel)
private theorem s36251x0_2 : Sum (candidate 36251) 1 217 (-1292) := join (a:=1) (n:=192) (m:=25) (z:=(-569)) (w:=(-723)) s36251x0_1 s36251x1_2
private theorem p36251x0_1 : Sum (page 36251) 0 32 25421 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36251x1_2 : Sum (page 36251) 32 32 (-20480) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36251x0_2 : Sum (page 36251) 0 64 4941 := join (a:=0) (n:=32) (m:=32) (z:=25421) (w:=(-20480)) p36251x0_1 p36251x1_2
private theorem p36251x2_3 : Sum (page 36251) 64 32 (-26123) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36251x3_4 : Sum (page 36251) 96 28 28551 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36251x2_4 : Sum (page 36251) 64 60 2428 := join (a:=64) (n:=32) (m:=28) (z:=(-26123)) (w:=28551) p36251x2_3 p36251x3_4
private theorem p36251x0_4 : Sum (page 36251) 0 124 7369 := join (a:=0) (n:=64) (m:=60) (z:=4941) (w:=2428) p36251x0_2 p36251x2_4
private theorem r36251 : Mixed 36251 36252 := rect_one (certify (K:=217) (blocks:=124) (s:=(-1292)) (t:=7369) (by decide +kernel) s36251x0_2 p36251x0_4 (by decide +kernel))
private theorem g36251 : Mixed 36252 36263 := from_sparse (skip_interval (n:=11) (w:=0x83604328081a20018080e04) (by decide +kernel))
private theorem s36263x0_1 : Sum (candidate 36263) 1 192 (-513) := checked (by decide +kernel)
private theorem s36263x1_2 : Sum (candidate 36263) 193 25 (-746) := checked (by decide +kernel)
private theorem s36263x0_2 : Sum (candidate 36263) 1 217 (-1259) := join (a:=1) (n:=192) (m:=25) (z:=(-513)) (w:=(-746)) s36263x0_1 s36263x1_2
private theorem p36263x0_1 : Sum (page 36263) 0 32 25366 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36263x1_2 : Sum (page 36263) 32 32 (-20507) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36263x0_2 : Sum (page 36263) 0 64 4859 := join (a:=0) (n:=32) (m:=32) (z:=25366) (w:=(-20507)) p36263x0_1 p36263x1_2
private theorem p36263x2_3 : Sum (page 36263) 64 32 (-26093) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36263x3_4 : Sum (page 36263) 96 28 28570 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36263x2_4 : Sum (page 36263) 64 60 2477 := join (a:=64) (n:=32) (m:=28) (z:=(-26093)) (w:=28570) p36263x2_3 p36263x3_4
private theorem p36263x0_4 : Sum (page 36263) 0 124 7336 := join (a:=0) (n:=64) (m:=60) (z:=4859) (w:=2477) p36263x0_2 p36263x2_4
private theorem r36263 : Mixed 36263 36264 := rect_one (certify (K:=217) (blocks:=124) (s:=(-1259)) (t:=7336) (by decide +kernel) s36263x0_2 p36263x0_4 (by decide +kernel))
private theorem g36263 : Mixed 36264 36269 := from_sparse (skip_interval (n:=5) (w:=0x4018080a08) (by decide +kernel))
private theorem s36269x0_1 : Sum (candidate 36269) 1 192 (-605) := checked (by decide +kernel)
private theorem s36269x1_2 : Sum (candidate 36269) 193 25 (-725) := checked (by decide +kernel)
private theorem s36269x0_2 : Sum (candidate 36269) 1 217 (-1330) := join (a:=1) (n:=192) (m:=25) (z:=(-605)) (w:=(-725)) s36269x0_1 s36269x1_2
private theorem p36269x0_1 : Sum (page 36269) 0 32 25373 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36269x1_2 : Sum (page 36269) 32 32 (-20471) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36269x0_2 : Sum (page 36269) 0 64 4902 := join (a:=0) (n:=32) (m:=32) (z:=25373) (w:=(-20471)) p36269x0_1 p36269x1_2
private theorem p36269x2_3 : Sum (page 36269) 64 32 (-26094) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36269x3_4 : Sum (page 36269) 96 28 28599 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36269x2_4 : Sum (page 36269) 64 60 2505 := join (a:=64) (n:=32) (m:=28) (z:=(-26094)) (w:=28599) p36269x2_3 p36269x3_4
private theorem p36269x0_4 : Sum (page 36269) 0 124 7407 := join (a:=0) (n:=64) (m:=60) (z:=4902) (w:=2505) p36269x0_2 p36269x2_4
private theorem r36269 : Mixed 36269 36270 := rect_one (certify (K:=217) (blocks:=124) (s:=(-1330)) (t:=7407) (by decide +kernel) s36269x0_2 p36269x0_4 (by decide +kernel))
private theorem g36269 : Mixed 36270 36277 := from_sparse (skip_interval (n:=7) (w:=0x103202018402602) (by decide +kernel))
private theorem s36277x0_1 : Sum (candidate 36277) 1 192 (-637) := checked (by decide +kernel)
private theorem s36277x1_2 : Sum (candidate 36277) 193 25 (-697) := checked (by decide +kernel)
private theorem s36277x0_2 : Sum (candidate 36277) 1 217 (-1334) := join (a:=1) (n:=192) (m:=25) (z:=(-637)) (w:=(-697)) s36277x0_1 s36277x1_2
private theorem p36277x0_1 : Sum (page 36277) 0 32 25384 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36277x1_2 : Sum (page 36277) 32 32 (-20464) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36277x0_2 : Sum (page 36277) 0 64 4920 := join (a:=0) (n:=32) (m:=32) (z:=25384) (w:=(-20464)) p36277x0_1 p36277x1_2
private theorem p36277x2_3 : Sum (page 36277) 64 32 (-26117) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36277x3_4 : Sum (page 36277) 96 28 28608 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36277x2_4 : Sum (page 36277) 64 60 2491 := join (a:=64) (n:=32) (m:=28) (z:=(-26117)) (w:=28608) p36277x2_3 p36277x3_4
private theorem p36277x0_4 : Sum (page 36277) 0 124 7411 := join (a:=0) (n:=64) (m:=60) (z:=4920) (w:=2491) p36277x0_2 p36277x2_4
private theorem r36277 : Mixed 36277 36278 := rect_one (certify (K:=217) (blocks:=124) (s:=(-1334)) (t:=7411) (by decide +kernel) s36277x0_2 p36277x0_4 (by decide +kernel))
private theorem g36277 : Mixed 36278 36293 := from_sparse (skip_interval (n:=15) (w:=0x100602059010602018101a02038201202) (by decide +kernel))
private theorem s36293x0_1 : Sum (candidate 36293) 1 192 (-614) := checked (by decide +kernel)
private theorem s36293x1_2 : Sum (candidate 36293) 193 24 (-758) := checked (by decide +kernel)
private theorem s36293x0_2 : Sum (candidate 36293) 1 216 (-1372) := join (a:=1) (n:=192) (m:=24) (z:=(-614)) (w:=(-758)) s36293x0_1 s36293x1_2
private theorem p36293x0_1 : Sum (page 36293) 0 32 25382 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36293x1_2 : Sum (page 36293) 32 32 (-20468) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36293x0_2 : Sum (page 36293) 0 64 4914 := join (a:=0) (n:=32) (m:=32) (z:=25382) (w:=(-20468)) p36293x0_1 p36293x1_2
private theorem p36293x2_3 : Sum (page 36293) 64 32 (-26079) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36293x3_4 : Sum (page 36293) 96 28 28586 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36293x2_4 : Sum (page 36293) 64 60 2507 := join (a:=64) (n:=32) (m:=28) (z:=(-26079)) (w:=28586) p36293x2_3 p36293x3_4
private theorem p36293x0_4 : Sum (page 36293) 0 124 7421 := join (a:=0) (n:=64) (m:=60) (z:=4914) (w:=2507) p36293x0_2 p36293x2_4
private theorem r36293 : Mixed 36293 36294 := rect_one (certify (K:=216) (blocks:=124) (s:=(-1372)) (t:=7421) (by decide +kernel) s36293x0_2 p36293x0_4 (by decide +kernel))
private theorem g36293 : Mixed 36294 36299 := from_sparse (skip_interval (n:=5) (w:=0x2048200a02) (by decide +kernel))
private theorem s36299x0_1 : Sum (candidate 36299) 1 192 (-602) := checked (by decide +kernel)
private theorem s36299x1_2 : Sum (candidate 36299) 193 26 (-731) := checked (by decide +kernel)
private theorem s36299x0_2 : Sum (candidate 36299) 1 218 (-1333) := join (a:=1) (n:=192) (m:=26) (z:=(-602)) (w:=(-731)) s36299x0_1 s36299x1_2
private theorem p36299x0_1 : Sum (page 36299) 0 32 25348 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36299x1_2 : Sum (page 36299) 32 32 (-20404) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36299x0_2 : Sum (page 36299) 0 64 4944 := join (a:=0) (n:=32) (m:=32) (z:=25348) (w:=(-20404)) p36299x0_1 p36299x1_2
private theorem p36299x2_3 : Sum (page 36299) 64 32 (-26124) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36299x3_4 : Sum (page 36299) 96 27 24476 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36299x2_4 : Sum (page 36299) 64 59 (-1648) := join (a:=64) (n:=32) (m:=27) (z:=(-26124)) (w:=24476) p36299x2_3 p36299x3_4
private theorem p36299x0_4 : Sum (page 36299) 0 123 3296 := join (a:=0) (n:=64) (m:=59) (z:=4944) (w:=(-1648)) p36299x0_2 p36299x2_4
private theorem r36299 : Mixed 36299 36300 := rect_one (certify (K:=218) (blocks:=123) (s:=(-1333)) (t:=3296) (by decide +kernel) s36299x0_2 p36299x0_4 (by decide +kernel))
private theorem g36299 : Mixed 36300 36307 := from_sparse (skip_interval (n:=7) (w:=0x80a10018083e04) (by decide +kernel))
private theorem s36307x0_1 : Sum (candidate 36307) 1 192 (-632) := checked (by decide +kernel)
private theorem s36307x1_2 : Sum (candidate 36307) 193 26 (-737) := checked (by decide +kernel)
private theorem s36307x0_2 : Sum (candidate 36307) 1 218 (-1369) := join (a:=1) (n:=192) (m:=26) (z:=(-632)) (w:=(-737)) s36307x0_1 s36307x1_2
private theorem p36307x0_1 : Sum (page 36307) 0 32 25362 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36307x1_2 : Sum (page 36307) 32 32 (-20400) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36307x0_2 : Sum (page 36307) 0 64 4962 := join (a:=0) (n:=32) (m:=32) (z:=25362) (w:=(-20400)) p36307x0_1 p36307x1_2
private theorem p36307x2_3 : Sum (page 36307) 64 32 (-26106) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36307x3_4 : Sum (page 36307) 96 27 24476 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36307x2_4 : Sum (page 36307) 64 59 (-1630) := join (a:=64) (n:=32) (m:=27) (z:=(-26106)) (w:=24476) p36307x2_3 p36307x3_4
private theorem p36307x0_4 : Sum (page 36307) 0 123 3332 := join (a:=0) (n:=64) (m:=59) (z:=4962) (w:=(-1630)) p36307x0_2 p36307x2_4
private theorem r36307 : Mixed 36307 36308 := rect_one (certify (K:=218) (blocks:=123) (s:=(-1369)) (t:=3332) (by decide +kernel) s36307x0_2 p36307x0_4 (by decide +kernel))
private theorem g36307 : Mixed 36308 36313 := from_sparse (skip_interval (n:=5) (w:=0x8058080604) (by decide +kernel))
private theorem s36313x0_1 : Sum (candidate 36313) 1 192 (-617) := checked (by decide +kernel)
private theorem s36313x1_2 : Sum (candidate 36313) 193 26 (-708) := checked (by decide +kernel)
private theorem s36313x0_2 : Sum (candidate 36313) 1 218 (-1325) := join (a:=1) (n:=192) (m:=26) (z:=(-617)) (w:=(-708)) s36313x0_1 s36313x1_2
private theorem p36313x0_1 : Sum (page 36313) 0 32 25372 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36313x1_2 : Sum (page 36313) 32 32 (-20390) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36313x0_2 : Sum (page 36313) 0 64 4982 := join (a:=0) (n:=32) (m:=32) (z:=25372) (w:=(-20390)) p36313x0_1 p36313x1_2
private theorem p36313x2_3 : Sum (page 36313) 64 32 (-26132) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36313x3_4 : Sum (page 36313) 96 27 24438 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36313x2_4 : Sum (page 36313) 64 59 (-1694) := join (a:=64) (n:=32) (m:=27) (z:=(-26132)) (w:=24438) p36313x2_3 p36313x3_4
private theorem p36313x0_4 : Sum (page 36313) 0 123 3288 := join (a:=0) (n:=64) (m:=59) (z:=4982) (w:=(-1694)) p36313x0_2 p36313x2_4
private theorem r36313 : Mixed 36313 36314 := rect_one (certify (K:=218) (blocks:=123) (s:=(-1325)) (t:=3288) (by decide +kernel) s36313x0_2 p36313x0_4 (by decide +kernel))
private theorem g36313 : Mixed 36314 36319 := from_sparse (skip_interval (n:=5) (w:=0x20b8103602) (by decide +kernel))
private theorem s36319x0_1 : Sum (candidate 36319) 1 192 (-626) := checked (by decide +kernel)
private theorem s36319x1_2 : Sum (candidate 36319) 193 26 (-695) := checked (by decide +kernel)
private theorem s36319x0_2 : Sum (candidate 36319) 1 218 (-1321) := join (a:=1) (n:=192) (m:=26) (z:=(-626)) (w:=(-695)) s36319x0_1 s36319x1_2
private theorem p36319x0_1 : Sum (page 36319) 0 32 25351 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36319x1_2 : Sum (page 36319) 32 32 (-20406) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36319x0_2 : Sum (page 36319) 0 64 4945 := join (a:=0) (n:=32) (m:=32) (z:=25351) (w:=(-20406)) p36319x0_1 p36319x1_2
private theorem p36319x2_3 : Sum (page 36319) 64 32 (-26082) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36319x3_4 : Sum (page 36319) 96 27 24421 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36319x2_4 : Sum (page 36319) 64 59 (-1661) := join (a:=64) (n:=32) (m:=27) (z:=(-26082)) (w:=24421) p36319x2_3 p36319x3_4
private theorem p36319x0_4 : Sum (page 36319) 0 123 3284 := join (a:=0) (n:=64) (m:=59) (z:=4945) (w:=(-1661)) p36319x0_2 p36319x2_4
private theorem r36319 : Mixed 36319 36320 := rect_one (certify (K:=218) (blocks:=123) (s:=(-1321)) (t:=3284) (by decide +kernel) s36319x0_2 p36319x0_4 (by decide +kernel))
private theorem g36319 : Mixed 36320 36341 := from_sparse (skip_interval (n:=21) (w:=0x4018080e10028081204178082208018083204038080620) (by decide +kernel))
private theorem s36341x0_1 : Sum (candidate 36341) 1 192 (-584) := checked (by decide +kernel)
private theorem s36341x1_2 : Sum (candidate 36341) 193 26 (-721) := checked (by decide +kernel)
private theorem s36341x0_2 : Sum (candidate 36341) 1 218 (-1305) := join (a:=1) (n:=192) (m:=26) (z:=(-584)) (w:=(-721)) s36341x0_1 s36341x1_2
private theorem p36341x0_1 : Sum (page 36341) 0 32 25339 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36341x1_2 : Sum (page 36341) 32 32 (-20431) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36341x0_2 : Sum (page 36341) 0 64 4908 := join (a:=0) (n:=32) (m:=32) (z:=25339) (w:=(-20431)) p36341x0_1 p36341x1_2
private theorem p36341x2_3 : Sum (page 36341) 64 32 (-25996) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36341x3_4 : Sum (page 36341) 96 27 24356 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36341x2_4 : Sum (page 36341) 64 59 (-1640) := join (a:=64) (n:=32) (m:=27) (z:=(-25996)) (w:=24356) p36341x2_3 p36341x3_4
private theorem p36341x0_4 : Sum (page 36341) 0 123 3268 := join (a:=0) (n:=64) (m:=59) (z:=4908) (w:=(-1640)) p36341x0_2 p36341x2_4
private theorem r36341 : Mixed 36341 36342 := rect_one (certify (K:=218) (blocks:=123) (s:=(-1305)) (t:=3268) (by decide +kernel) s36341x0_2 p36341x0_4 (by decide +kernel))
private theorem g36341 : Mixed 36342 36343 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s36343x0_1 : Sum (candidate 36343) 1 192 (-622) := checked (by decide +kernel)
private theorem s36343x1_2 : Sum (candidate 36343) 193 26 (-728) := checked (by decide +kernel)
private theorem s36343x0_2 : Sum (candidate 36343) 1 218 (-1350) := join (a:=1) (n:=192) (m:=26) (z:=(-622)) (w:=(-728)) s36343x0_1 s36343x1_2
private theorem p36343x0_1 : Sum (page 36343) 0 32 25318 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36343x1_2 : Sum (page 36343) 32 32 (-20408) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36343x0_2 : Sum (page 36343) 0 64 4910 := join (a:=0) (n:=32) (m:=32) (z:=25318) (w:=(-20408)) p36343x0_1 p36343x1_2
private theorem p36343x2_3 : Sum (page 36343) 64 32 (-25966) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36343x3_4 : Sum (page 36343) 96 27 24369 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36343x2_4 : Sum (page 36343) 64 59 (-1597) := join (a:=64) (n:=32) (m:=27) (z:=(-25966)) (w:=24369) p36343x2_3 p36343x3_4
private theorem p36343x0_4 : Sum (page 36343) 0 123 3313 := join (a:=0) (n:=64) (m:=59) (z:=4910) (w:=(-1597)) p36343x0_2 p36343x2_4
private theorem r36343 : Mixed 36343 36344 := rect_one (certify (K:=218) (blocks:=123) (s:=(-1350)) (t:=3313) (by decide +kernel) s36343x0_2 p36343x0_4 (by decide +kernel))
private theorem g36343 : Mixed 36344 36353 := from_sparse (skip_interval (n:=9) (w:=0x47048094604098080608) (by decide +kernel))
private theorem s36353x0_1 : Sum (candidate 36353) 1 192 (-613) := checked (by decide +kernel)
private theorem s36353x1_2 : Sum (candidate 36353) 193 26 (-743) := checked (by decide +kernel)
private theorem s36353x0_2 : Sum (candidate 36353) 1 218 (-1356) := join (a:=1) (n:=192) (m:=26) (z:=(-613)) (w:=(-743)) s36353x0_1 s36353x1_2
private theorem p36353x0_1 : Sum (page 36353) 0 32 25335 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36353x1_2 : Sum (page 36353) 32 32 (-20431) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36353x0_2 : Sum (page 36353) 0 64 4904 := join (a:=0) (n:=32) (m:=32) (z:=25335) (w:=(-20431)) p36353x0_1 p36353x1_2
private theorem p36353x2_3 : Sum (page 36353) 64 32 (-25980) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36353x3_4 : Sum (page 36353) 96 27 24395 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36353x2_4 : Sum (page 36353) 64 59 (-1585) := join (a:=64) (n:=32) (m:=27) (z:=(-25980)) (w:=24395) p36353x2_3 p36353x3_4
private theorem p36353x0_4 : Sum (page 36353) 0 123 3319 := join (a:=0) (n:=64) (m:=59) (z:=4904) (w:=(-1585)) p36353x0_2 p36353x2_4
private theorem r36353 : Mixed 36353 36354 := rect_one (certify (K:=218) (blocks:=123) (s:=(-1356)) (t:=3319) (by decide +kernel) s36353x0_2 p36353x0_4 (by decide +kernel))
private theorem g36353 : Mixed 36354 36373 := from_sparse (skip_interval (n:=19) (w:=0x104a0228840520202810060206820ce02018100a02) (by decide +kernel))
private theorem h0_1 : Mixed 35869 35870 := r35869
private theorem h1_2 : Mixed 35870 35879 := g35869
private theorem h2_3 : Mixed 35879 35880 := r35879
private theorem h1_3 : Mixed 35870 35880 := mixed_join (b:=35879) h1_2 h2_3
private theorem h0_3 : Mixed 35869 35880 := mixed_join (b:=35870) h0_1 h1_3
private theorem h3_4 : Mixed 35880 35897 := g35879
private theorem h4_5 : Mixed 35897 35898 := r35897
private theorem h5_6 : Mixed 35898 35899 := g35897
private theorem h4_6 : Mixed 35897 35899 := mixed_join (b:=35898) h4_5 h5_6
private theorem h3_6 : Mixed 35880 35899 := mixed_join (b:=35897) h3_4 h4_6
private theorem h0_6 : Mixed 35869 35899 := mixed_join (b:=35880) h0_3 h3_6
private theorem h6_7 : Mixed 35899 35900 := r35899
private theorem h7_8 : Mixed 35900 35911 := g35899
private theorem h8_9 : Mixed 35911 35912 := r35911
private theorem h7_9 : Mixed 35900 35912 := mixed_join (b:=35911) h7_8 h8_9
private theorem h6_9 : Mixed 35899 35912 := mixed_join (b:=35900) h6_7 h7_9
private theorem h9_10 : Mixed 35912 35923 := g35911
private theorem h10_11 : Mixed 35923 35924 := r35923
private theorem h11_12 : Mixed 35924 35933 := g35923
private theorem h10_12 : Mixed 35923 35933 := mixed_join (b:=35924) h10_11 h11_12
private theorem h9_12 : Mixed 35912 35933 := mixed_join (b:=35923) h9_10 h10_12
private theorem h6_12 : Mixed 35899 35933 := mixed_join (b:=35912) h6_9 h9_12
private theorem h0_12 : Mixed 35869 35933 := mixed_join (b:=35899) h0_6 h6_12
private theorem h12_13 : Mixed 35933 35934 := r35933
private theorem h13_14 : Mixed 35934 35951 := g35933
private theorem h14_15 : Mixed 35951 35952 := r35951
private theorem h13_15 : Mixed 35934 35952 := mixed_join (b:=35951) h13_14 h14_15
private theorem h12_15 : Mixed 35933 35952 := mixed_join (b:=35934) h12_13 h13_15
private theorem h15_16 : Mixed 35952 35963 := g35951
private theorem h16_17 : Mixed 35963 35964 := r35963
private theorem h17_18 : Mixed 35964 35969 := g35963
private theorem h16_18 : Mixed 35963 35969 := mixed_join (b:=35964) h16_17 h17_18
private theorem h15_18 : Mixed 35952 35969 := mixed_join (b:=35963) h15_16 h16_18
private theorem h12_18 : Mixed 35933 35969 := mixed_join (b:=35952) h12_15 h15_18
private theorem h18_19 : Mixed 35969 35970 := r35969
private theorem h19_20 : Mixed 35970 35977 := g35969
private theorem h20_21 : Mixed 35977 35978 := r35977
private theorem h19_21 : Mixed 35970 35978 := mixed_join (b:=35977) h19_20 h20_21
private theorem h18_21 : Mixed 35969 35978 := mixed_join (b:=35970) h18_19 h19_21
private theorem h21_22 : Mixed 35978 35983 := g35977
private theorem h22_23 : Mixed 35983 35984 := r35983
private theorem h23_24 : Mixed 35984 35993 := g35983
private theorem h22_24 : Mixed 35983 35993 := mixed_join (b:=35984) h22_23 h23_24
private theorem h21_24 : Mixed 35978 35993 := mixed_join (b:=35983) h21_22 h22_24
private theorem h18_24 : Mixed 35969 35993 := mixed_join (b:=35978) h18_21 h21_24
private theorem h12_24 : Mixed 35933 35993 := mixed_join (b:=35969) h12_18 h18_24
private theorem h0_24 : Mixed 35869 35993 := mixed_join (b:=35933) h0_12 h12_24
private theorem h24_25 : Mixed 35993 35994 := r35993
private theorem h25_26 : Mixed 35994 35999 := g35993
private theorem h26_27 : Mixed 35999 36000 := r35999
private theorem h25_27 : Mixed 35994 36000 := mixed_join (b:=35999) h25_26 h26_27
private theorem h24_27 : Mixed 35993 36000 := mixed_join (b:=35994) h24_25 h25_27
private theorem h27_28 : Mixed 36000 36007 := g35999
private theorem h28_29 : Mixed 36007 36008 := r36007
private theorem h29_30 : Mixed 36008 36011 := g36007
private theorem h28_30 : Mixed 36007 36011 := mixed_join (b:=36008) h28_29 h29_30
private theorem h27_30 : Mixed 36000 36011 := mixed_join (b:=36007) h27_28 h28_30
private theorem h24_30 : Mixed 35993 36011 := mixed_join (b:=36000) h24_27 h27_30
private theorem h30_31 : Mixed 36011 36012 := r36011
private theorem h31_32 : Mixed 36012 36013 := g36011
private theorem h32_33 : Mixed 36013 36014 := r36013
private theorem h31_33 : Mixed 36012 36014 := mixed_join (b:=36013) h31_32 h32_33
private theorem h30_33 : Mixed 36011 36014 := mixed_join (b:=36012) h30_31 h31_33
private theorem h33_34 : Mixed 36014 36017 := g36013
private theorem h34_35 : Mixed 36017 36018 := r36017
private theorem h35_36 : Mixed 36018 36037 := g36017
private theorem h34_36 : Mixed 36017 36037 := mixed_join (b:=36018) h34_35 h35_36
private theorem h33_36 : Mixed 36014 36037 := mixed_join (b:=36017) h33_34 h34_36
private theorem h30_36 : Mixed 36011 36037 := mixed_join (b:=36014) h30_33 h33_36
private theorem h24_36 : Mixed 35993 36037 := mixed_join (b:=36011) h24_30 h30_36
private theorem h36_37 : Mixed 36037 36038 := r36037
private theorem h37_38 : Mixed 36038 36061 := g36037
private theorem h38_39 : Mixed 36061 36062 := r36061
private theorem h37_39 : Mixed 36038 36062 := mixed_join (b:=36061) h37_38 h38_39
private theorem h36_39 : Mixed 36037 36062 := mixed_join (b:=36038) h36_37 h37_39
private theorem h39_40 : Mixed 36062 36067 := g36061
private theorem h40_41 : Mixed 36067 36068 := r36067
private theorem h41_42 : Mixed 36068 36073 := g36067
private theorem h40_42 : Mixed 36067 36073 := mixed_join (b:=36068) h40_41 h41_42
private theorem h39_42 : Mixed 36062 36073 := mixed_join (b:=36067) h39_40 h40_42
private theorem h36_42 : Mixed 36037 36073 := mixed_join (b:=36062) h36_39 h39_42
private theorem h42_43 : Mixed 36073 36074 := r36073
private theorem h43_44 : Mixed 36074 36083 := g36073
private theorem h44_45 : Mixed 36083 36084 := r36083
private theorem h43_45 : Mixed 36074 36084 := mixed_join (b:=36083) h43_44 h44_45
private theorem h42_45 : Mixed 36073 36084 := mixed_join (b:=36074) h42_43 h43_45
private theorem h45_46 : Mixed 36084 36097 := g36083
private theorem h46_47 : Mixed 36097 36098 := r36097
private theorem h47_48 : Mixed 36098 36107 := g36097
private theorem h46_48 : Mixed 36097 36107 := mixed_join (b:=36098) h46_47 h47_48
private theorem h45_48 : Mixed 36084 36107 := mixed_join (b:=36097) h45_46 h46_48
private theorem h42_48 : Mixed 36073 36107 := mixed_join (b:=36084) h42_45 h45_48
private theorem h36_48 : Mixed 36037 36107 := mixed_join (b:=36073) h36_42 h42_48
private theorem h24_48 : Mixed 35993 36107 := mixed_join (b:=36037) h24_36 h36_48
private theorem h0_48 : Mixed 35869 36107 := mixed_join (b:=35993) h0_24 h24_48
private theorem h48_49 : Mixed 36107 36108 := r36107
private theorem h49_50 : Mixed 36108 36109 := g36107
private theorem h50_51 : Mixed 36109 36110 := r36109
private theorem h49_51 : Mixed 36108 36110 := mixed_join (b:=36109) h49_50 h50_51
private theorem h48_51 : Mixed 36107 36110 := mixed_join (b:=36108) h48_49 h49_51
private theorem h51_52 : Mixed 36110 36131 := g36109
private theorem h52_53 : Mixed 36131 36132 := r36131
private theorem h53_54 : Mixed 36132 36137 := g36131
private theorem h52_54 : Mixed 36131 36137 := mixed_join (b:=36132) h52_53 h53_54
private theorem h51_54 : Mixed 36110 36137 := mixed_join (b:=36131) h51_52 h52_54
private theorem h48_54 : Mixed 36107 36137 := mixed_join (b:=36110) h48_51 h51_54
private theorem h54_55 : Mixed 36137 36138 := r36137
private theorem h55_56 : Mixed 36138 36151 := g36137
private theorem h56_57 : Mixed 36151 36152 := r36151
private theorem h55_57 : Mixed 36138 36152 := mixed_join (b:=36151) h55_56 h56_57
private theorem h54_57 : Mixed 36137 36152 := mixed_join (b:=36138) h54_55 h55_57
private theorem h57_58 : Mixed 36152 36161 := g36151
private theorem h58_59 : Mixed 36161 36162 := r36161
private theorem h59_60 : Mixed 36162 36187 := g36161
private theorem h58_60 : Mixed 36161 36187 := mixed_join (b:=36162) h58_59 h59_60
private theorem h57_60 : Mixed 36152 36187 := mixed_join (b:=36161) h57_58 h58_60
private theorem h54_60 : Mixed 36137 36187 := mixed_join (b:=36152) h54_57 h57_60
private theorem h48_60 : Mixed 36107 36187 := mixed_join (b:=36137) h48_54 h54_60
private theorem h60_61 : Mixed 36187 36188 := r36187
private theorem h61_62 : Mixed 36188 36191 := g36187
private theorem h62_63 : Mixed 36191 36192 := r36191
private theorem h61_63 : Mixed 36188 36192 := mixed_join (b:=36191) h61_62 h62_63
private theorem h60_63 : Mixed 36187 36192 := mixed_join (b:=36188) h60_61 h61_63
private theorem h63_64 : Mixed 36192 36209 := g36191
private theorem h64_65 : Mixed 36209 36210 := r36209
private theorem h65_66 : Mixed 36210 36217 := g36209
private theorem h64_66 : Mixed 36209 36217 := mixed_join (b:=36210) h64_65 h65_66
private theorem h63_66 : Mixed 36192 36217 := mixed_join (b:=36209) h63_64 h64_66
private theorem h60_66 : Mixed 36187 36217 := mixed_join (b:=36192) h60_63 h63_66
private theorem h66_67 : Mixed 36217 36218 := r36217
private theorem h67_68 : Mixed 36218 36229 := g36217
private theorem h68_69 : Mixed 36229 36230 := r36229
private theorem h67_69 : Mixed 36218 36230 := mixed_join (b:=36229) h67_68 h68_69
private theorem h66_69 : Mixed 36217 36230 := mixed_join (b:=36218) h66_67 h67_69
private theorem h69_70 : Mixed 36230 36241 := g36229
private theorem h70_71 : Mixed 36241 36242 := r36241
private theorem h71_72 : Mixed 36242 36251 := g36241
private theorem h70_72 : Mixed 36241 36251 := mixed_join (b:=36242) h70_71 h71_72
private theorem h69_72 : Mixed 36230 36251 := mixed_join (b:=36241) h69_70 h70_72
private theorem h66_72 : Mixed 36217 36251 := mixed_join (b:=36230) h66_69 h69_72
private theorem h60_72 : Mixed 36187 36251 := mixed_join (b:=36217) h60_66 h66_72
private theorem h48_72 : Mixed 36107 36251 := mixed_join (b:=36187) h48_60 h60_72
private theorem h72_73 : Mixed 36251 36252 := r36251
private theorem h73_74 : Mixed 36252 36263 := g36251
private theorem h74_75 : Mixed 36263 36264 := r36263
private theorem h73_75 : Mixed 36252 36264 := mixed_join (b:=36263) h73_74 h74_75
private theorem h72_75 : Mixed 36251 36264 := mixed_join (b:=36252) h72_73 h73_75
private theorem h75_76 : Mixed 36264 36269 := g36263
private theorem h76_77 : Mixed 36269 36270 := r36269
private theorem h77_78 : Mixed 36270 36277 := g36269
private theorem h76_78 : Mixed 36269 36277 := mixed_join (b:=36270) h76_77 h77_78
private theorem h75_78 : Mixed 36264 36277 := mixed_join (b:=36269) h75_76 h76_78
private theorem h72_78 : Mixed 36251 36277 := mixed_join (b:=36264) h72_75 h75_78
private theorem h78_79 : Mixed 36277 36278 := r36277
private theorem h79_80 : Mixed 36278 36293 := g36277
private theorem h80_81 : Mixed 36293 36294 := r36293
private theorem h79_81 : Mixed 36278 36294 := mixed_join (b:=36293) h79_80 h80_81
private theorem h78_81 : Mixed 36277 36294 := mixed_join (b:=36278) h78_79 h79_81
private theorem h81_82 : Mixed 36294 36299 := g36293
private theorem h82_83 : Mixed 36299 36300 := r36299
private theorem h83_84 : Mixed 36300 36307 := g36299
private theorem h82_84 : Mixed 36299 36307 := mixed_join (b:=36300) h82_83 h83_84
private theorem h81_84 : Mixed 36294 36307 := mixed_join (b:=36299) h81_82 h82_84
private theorem h78_84 : Mixed 36277 36307 := mixed_join (b:=36294) h78_81 h81_84
private theorem h72_84 : Mixed 36251 36307 := mixed_join (b:=36277) h72_78 h78_84
private theorem h84_85 : Mixed 36307 36308 := r36307
private theorem h85_86 : Mixed 36308 36313 := g36307
private theorem h86_87 : Mixed 36313 36314 := r36313
private theorem h85_87 : Mixed 36308 36314 := mixed_join (b:=36313) h85_86 h86_87
private theorem h84_87 : Mixed 36307 36314 := mixed_join (b:=36308) h84_85 h85_87
private theorem h87_88 : Mixed 36314 36319 := g36313
private theorem h88_89 : Mixed 36319 36320 := r36319
private theorem h89_90 : Mixed 36320 36341 := g36319
private theorem h88_90 : Mixed 36319 36341 := mixed_join (b:=36320) h88_89 h89_90
private theorem h87_90 : Mixed 36314 36341 := mixed_join (b:=36319) h87_88 h88_90
private theorem h84_90 : Mixed 36307 36341 := mixed_join (b:=36314) h84_87 h87_90
private theorem h90_91 : Mixed 36341 36342 := r36341
private theorem h91_92 : Mixed 36342 36343 := g36341
private theorem h92_93 : Mixed 36343 36344 := r36343
private theorem h91_93 : Mixed 36342 36344 := mixed_join (b:=36343) h91_92 h92_93
private theorem h90_93 : Mixed 36341 36344 := mixed_join (b:=36342) h90_91 h91_93
private theorem h93_94 : Mixed 36344 36353 := g36343
private theorem h94_95 : Mixed 36353 36354 := r36353
private theorem h95_96 : Mixed 36354 36373 := g36353
private theorem h94_96 : Mixed 36353 36373 := mixed_join (b:=36354) h94_95 h95_96
private theorem h93_96 : Mixed 36344 36373 := mixed_join (b:=36353) h93_94 h94_96
private theorem h90_96 : Mixed 36341 36373 := mixed_join (b:=36344) h90_93 h93_96
private theorem h84_96 : Mixed 36307 36373 := mixed_join (b:=36341) h84_90 h90_96
private theorem h72_96 : Mixed 36251 36373 := mixed_join (b:=36307) h72_84 h84_96
private theorem h48_96 : Mixed 36107 36373 := mixed_join (b:=36251) h48_72 h72_96
private theorem h0_96 : Mixed 35869 36373 := mixed_join (b:=36107) h0_48 h48_96
public theorem rows : Mixed 35869 36373 := h0_96
end ButheNumeric.Rect.RectGroup081
