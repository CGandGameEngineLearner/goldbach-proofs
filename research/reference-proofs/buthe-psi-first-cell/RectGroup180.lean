module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup180
private theorem s87917x0_1 : Sum (candidate 87917) 1 138 (-486) := checked (by decide +kernel)
private theorem p87917x0_1 : Sum (page 87917) 0 32 10459 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87917x1_2 : Sum (page 87917) 32 32 (-8415) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87917x2_3 : Sum (page 87917) 64 16 (-4455) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87917x1_3 : Sum (page 87917) 32 48 (-12870) := join (a:=32) (n:=32) (m:=16) (z:=(-8415)) (w:=(-4455)) p87917x1_2 p87917x2_3
private theorem p87917x0_3 : Sum (page 87917) 0 80 (-2411) := join (a:=0) (n:=32) (m:=48) (z:=10459) (w:=(-12870)) p87917x0_1 p87917x1_3
private theorem r87917 : Mixed 87917 87918 := rect_one (certify (K:=138) (blocks:=80) (s:=(-486)) (t:=(-2411)) (by decide +kernel) s87917x0_1 p87917x0_3 (by decide +kernel))
private theorem g87917 : Mixed 87918 87931 := from_sparse (skip_interval (n:=13) (w:=0x20b82006020c8101602048401a02) (by decide +kernel))
private theorem s87931x0_1 : Sum (candidate 87931) 1 138 (-492) := checked (by decide +kernel)
private theorem p87931x0_1 : Sum (page 87931) 0 32 10466 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87931x1_2 : Sum (page 87931) 32 32 (-8423) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87931x2_3 : Sum (page 87931) 64 16 (-4448) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87931x1_3 : Sum (page 87931) 32 48 (-12871) := join (a:=32) (n:=32) (m:=16) (z:=(-8423)) (w:=(-4448)) p87931x1_2 p87931x2_3
private theorem p87931x0_3 : Sum (page 87931) 0 80 (-2405) := join (a:=0) (n:=32) (m:=48) (z:=10466) (w:=(-12871)) p87931x0_1 p87931x1_3
private theorem r87931 : Mixed 87931 87932 := rect_one (certify (K:=138) (blocks:=80) (s:=(-492)) (t:=(-2405)) (by decide +kernel) s87931x0_1 p87931x0_3 (by decide +kernel))
private theorem g87931 : Mixed 87932 87943 := from_sparse (skip_interval (n:=11) (w:=0x80e040d8085e80028080604) (by decide +kernel))
private theorem s87943x0_1 : Sum (candidate 87943) 1 138 (-503) := checked (by decide +kernel)
private theorem p87943x0_1 : Sum (page 87943) 0 32 10423 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87943x1_2 : Sum (page 87943) 32 32 (-8381) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87943x2_3 : Sum (page 87943) 64 16 (-4436) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87943x1_3 : Sum (page 87943) 32 48 (-12817) := join (a:=32) (n:=32) (m:=16) (z:=(-8381)) (w:=(-4436)) p87943x1_2 p87943x2_3
private theorem p87943x0_3 : Sum (page 87943) 0 80 (-2394) := join (a:=0) (n:=32) (m:=48) (z:=10423) (w:=(-12817)) p87943x0_1 p87943x1_3
private theorem r87943 : Mixed 87943 87944 := rect_one (certify (K:=138) (blocks:=80) (s:=(-503)) (t:=(-2394)) (by decide +kernel) s87943x0_1 p87943x0_3 (by decide +kernel))
private theorem g87943 : Mixed 87944 87959 := from_sparse (skip_interval (n:=15) (w:=0x812040280a3210018084a040f8080608) (by decide +kernel))
private theorem s87959x0_1 : Sum (candidate 87959) 1 138 (-487) := checked (by decide +kernel)
private theorem p87959x0_1 : Sum (page 87959) 0 32 10411 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87959x1_2 : Sum (page 87959) 32 32 (-8390) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87959x2_3 : Sum (page 87959) 64 16 (-4431) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87959x1_3 : Sum (page 87959) 32 48 (-12821) := join (a:=32) (n:=32) (m:=16) (z:=(-8390)) (w:=(-4431)) p87959x1_2 p87959x2_3
private theorem p87959x0_3 : Sum (page 87959) 0 80 (-2410) := join (a:=0) (n:=32) (m:=48) (z:=10411) (w:=(-12821)) p87959x0_1 p87959x1_3
private theorem r87959 : Mixed 87959 87960 := rect_one (certify (K:=138) (blocks:=80) (s:=(-487)) (t:=(-2410)) (by decide +kernel) s87959x0_1 p87959x0_3 (by decide +kernel))
private theorem g87959 : Mixed 87960 87961 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s87961x0_1 : Sum (candidate 87961) 1 138 (-490) := checked (by decide +kernel)
private theorem p87961x0_1 : Sum (page 87961) 0 32 10428 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87961x1_2 : Sum (page 87961) 32 32 (-8408) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87961x2_3 : Sum (page 87961) 64 16 (-4427) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87961x1_3 : Sum (page 87961) 32 48 (-12835) := join (a:=32) (n:=32) (m:=16) (z:=(-8408)) (w:=(-4427)) p87961x1_2 p87961x2_3
private theorem p87961x0_3 : Sum (page 87961) 0 80 (-2407) := join (a:=0) (n:=32) (m:=48) (z:=10428) (w:=(-12835)) p87961x0_1 p87961x1_3
private theorem r87961 : Mixed 87961 87962 := rect_one (certify (K:=138) (blocks:=80) (s:=(-490)) (t:=(-2407)) (by decide +kernel) s87961x0_1 p87961x0_3 (by decide +kernel))
private theorem g87961 : Mixed 87962 87973 := from_sparse (skip_interval (n:=11) (w:=0x101a0201880f202028100602) (by decide +kernel))
private theorem s87973x0_1 : Sum (candidate 87973) 1 138 (-505) := checked (by decide +kernel)
private theorem p87973x0_1 : Sum (page 87973) 0 32 10448 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87973x1_2 : Sum (page 87973) 32 32 (-8414) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87973x2_3 : Sum (page 87973) 64 16 (-4426) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87973x1_3 : Sum (page 87973) 32 48 (-12840) := join (a:=32) (n:=32) (m:=16) (z:=(-8414)) (w:=(-4426)) p87973x1_2 p87973x2_3
private theorem p87973x0_3 : Sum (page 87973) 0 80 (-2392) := join (a:=0) (n:=32) (m:=48) (z:=10448) (w:=(-12840)) p87973x0_1 p87973x1_3
private theorem r87973 : Mixed 87973 87974 := rect_one (certify (K:=138) (blocks:=80) (s:=(-505)) (t:=(-2392)) (by decide +kernel) s87973x0_1 p87973x0_3 (by decide +kernel))
private theorem g87973 : Mixed 87974 87977 := from_sparse (skip_interval (n:=3) (w:=0x201202) (by decide +kernel))
private theorem s87977x0_1 : Sum (candidate 87977) 1 138 (-473) := checked (by decide +kernel)
private theorem p87977x0_1 : Sum (page 87977) 0 32 10459 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87977x1_2 : Sum (page 87977) 32 32 (-8447) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87977x2_3 : Sum (page 87977) 64 16 (-4436) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87977x1_3 : Sum (page 87977) 32 48 (-12883) := join (a:=32) (n:=32) (m:=16) (z:=(-8447)) (w:=(-4436)) p87977x1_2 p87977x2_3
private theorem p87977x0_3 : Sum (page 87977) 0 80 (-2424) := join (a:=0) (n:=32) (m:=48) (z:=10459) (w:=(-12883)) p87977x0_1 p87977x1_3
private theorem r87977 : Mixed 87977 87978 := rect_one (certify (K:=138) (blocks:=80) (s:=(-473)) (t:=(-2424)) (by decide +kernel) s87977x0_1 p87977x0_3 (by decide +kernel))
private theorem g87977 : Mixed 87978 87991 := from_sparse (skip_interval (n:=13) (w:=0x2058100602028400e0201810c202) (by decide +kernel))
private theorem s87991x0_1 : Sum (candidate 87991) 1 138 (-500) := checked (by decide +kernel)
private theorem p87991x0_1 : Sum (page 87991) 0 32 10443 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87991x1_2 : Sum (page 87991) 32 32 (-8422) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87991x2_3 : Sum (page 87991) 64 16 (-4418) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87991x1_3 : Sum (page 87991) 32 48 (-12840) := join (a:=32) (n:=32) (m:=16) (z:=(-8422)) (w:=(-4418)) p87991x1_2 p87991x2_3
private theorem p87991x0_3 : Sum (page 87991) 0 80 (-2397) := join (a:=0) (n:=32) (m:=48) (z:=10443) (w:=(-12840)) p87991x0_1 p87991x1_3
private theorem r87991 : Mixed 87991 87992 := rect_one (certify (K:=138) (blocks:=80) (s:=(-500)) (t:=(-2397)) (by decide +kernel) s87991x0_1 p87991x0_3 (by decide +kernel))
private theorem g87991 : Mixed 87992 88001 := from_sparse (skip_interval (n:=9) (w:=0x40018080e04028083608) (by decide +kernel))
private theorem s88001x0_1 : Sum (candidate 88001) 1 140 (-576) := checked (by decide +kernel)
private theorem p88001x0_1 : Sum (page 88001) 0 32 10459 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88001x1_2 : Sum (page 88001) 32 32 (-8405) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88001x2_3 : Sum (page 88001) 64 15 (-637) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88001x1_3 : Sum (page 88001) 32 47 (-9042) := join (a:=32) (n:=32) (m:=15) (z:=(-8405)) (w:=(-637)) p88001x1_2 p88001x2_3
private theorem p88001x0_3 : Sum (page 88001) 0 79 1417 := join (a:=0) (n:=32) (m:=47) (z:=10459) (w:=(-9042)) p88001x0_1 p88001x1_3
private theorem r88001 : Mixed 88001 88002 := rect_one (certify (K:=140) (blocks:=79) (s:=(-576)) (t:=1417) (by decide +kernel) s88001x0_1 p88001x0_3 (by decide +kernel))
private theorem g88001 : Mixed 88002 88003 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s88003x0_1 : Sum (candidate 88003) 1 140 (-585) := checked (by decide +kernel)
private theorem p88003x0_1 : Sum (page 88003) 0 32 10460 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88003x1_2 : Sum (page 88003) 32 32 (-8400) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88003x2_3 : Sum (page 88003) 64 15 (-634) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88003x1_3 : Sum (page 88003) 32 47 (-9034) := join (a:=32) (n:=32) (m:=15) (z:=(-8400)) (w:=(-634)) p88003x1_2 p88003x2_3
private theorem p88003x0_3 : Sum (page 88003) 0 79 1426 := join (a:=0) (n:=32) (m:=47) (z:=10460) (w:=(-9034)) p88003x0_1 p88003x1_3
private theorem r88003 : Mixed 88003 88004 := rect_one (certify (K:=140) (blocks:=79) (s:=(-585)) (t:=1426) (by decide +kernel) s88003x0_1 p88003x0_3 (by decide +kernel))
private theorem g88003 : Mixed 88004 88007 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s88007x0_1 : Sum (candidate 88007) 1 140 (-586) := checked (by decide +kernel)
private theorem p88007x0_1 : Sum (page 88007) 0 32 10461 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88007x1_2 : Sum (page 88007) 32 32 (-8407) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88007x2_3 : Sum (page 88007) 64 15 (-627) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88007x1_3 : Sum (page 88007) 32 47 (-9034) := join (a:=32) (n:=32) (m:=15) (z:=(-8407)) (w:=(-627)) p88007x1_2 p88007x2_3
private theorem p88007x0_3 : Sum (page 88007) 0 79 1427 := join (a:=0) (n:=32) (m:=47) (z:=10461) (w:=(-9034)) p88007x0_1 p88007x1_3
private theorem r88007 : Mixed 88007 88008 := rect_one (certify (K:=140) (blocks:=79) (s:=(-586)) (t:=1427) (by decide +kernel) s88007x0_1 p88007x0_3 (by decide +kernel))
private theorem g88007 : Mixed 88008 88019 := from_sparse (skip_interval (n:=11) (w:=0x806100280a3604048082208) (by decide +kernel))
private theorem s88019x0_1 : Sum (candidate 88019) 1 140 (-623) := checked (by decide +kernel)
private theorem p88019x0_1 : Sum (page 88019) 0 32 10469 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88019x1_2 : Sum (page 88019) 32 32 (-8385) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88019x2_3 : Sum (page 88019) 64 15 (-620) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88019x1_3 : Sum (page 88019) 32 47 (-9005) := join (a:=32) (n:=32) (m:=15) (z:=(-8385)) (w:=(-620)) p88019x1_2 p88019x2_3
private theorem p88019x0_3 : Sum (page 88019) 0 79 1464 := join (a:=0) (n:=32) (m:=47) (z:=10469) (w:=(-9005)) p88019x0_1 p88019x1_3
private theorem r88019 : Mixed 88019 88020 := rect_one (certify (K:=140) (blocks:=79) (s:=(-623)) (t:=1464) (by decide +kernel) s88019x0_1 p88019x0_3 (by decide +kernel))
private theorem g88019 : Mixed 88020 88037 := from_sparse (skip_interval (n:=17) (w:=0x4018081620178081204098083208018082e04) (by decide +kernel))
private theorem s88037x0_1 : Sum (candidate 88037) 1 140 (-619) := checked (by decide +kernel)
private theorem p88037x0_1 : Sum (page 88037) 0 32 10464 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88037x1_2 : Sum (page 88037) 32 32 (-8390) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88037x2_3 : Sum (page 88037) 64 15 (-614) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88037x1_3 : Sum (page 88037) 32 47 (-9004) := join (a:=32) (n:=32) (m:=15) (z:=(-8390)) (w:=(-614)) p88037x1_2 p88037x2_3
private theorem p88037x0_3 : Sum (page 88037) 0 79 1460 := join (a:=0) (n:=32) (m:=47) (z:=10464) (w:=(-9004)) p88037x0_1 p88037x1_3
private theorem r88037 : Mixed 88037 88038 := rect_one (certify (K:=140) (blocks:=79) (s:=(-619)) (t:=1460) (by decide +kernel) s88037x0_1 p88037x0_3 (by decide +kernel))
private theorem g88037 : Mixed 88038 88069 := from_sparse (skip_interval (n:=31) (w:=0x100e02048aca602358100602568200a02018117e0254840a202028102202018200e02) (by decide +kernel))
private theorem s88069x0_1 : Sum (candidate 88069) 1 140 (-627) := checked (by decide +kernel)
private theorem p88069x0_1 : Sum (page 88069) 0 32 10453 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88069x1_2 : Sum (page 88069) 32 32 (-8379) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88069x2_3 : Sum (page 88069) 64 15 (-606) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88069x1_3 : Sum (page 88069) 32 47 (-8985) := join (a:=32) (n:=32) (m:=15) (z:=(-8379)) (w:=(-606)) p88069x1_2 p88069x2_3
private theorem p88069x0_3 : Sum (page 88069) 0 79 1468 := join (a:=0) (n:=32) (m:=47) (z:=10453) (w:=(-8985)) p88069x0_1 p88069x1_3
private theorem r88069 : Mixed 88069 88070 := rect_one (certify (K:=140) (blocks:=79) (s:=(-627)) (t:=1468) (by decide +kernel) s88069x0_1 p88069x0_3 (by decide +kernel))
private theorem g88069 : Mixed 88070 88079 := from_sparse (skip_interval (n:=9) (w:=0x20181032020e8200602) (by decide +kernel))
private theorem s88079x0_1 : Sum (candidate 88079) 1 140 (-620) := checked (by decide +kernel)
private theorem p88079x0_1 : Sum (page 88079) 0 32 10424 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88079x1_2 : Sum (page 88079) 32 32 (-8369) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88079x2_3 : Sum (page 88079) 64 15 (-594) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88079x1_3 : Sum (page 88079) 32 47 (-8963) := join (a:=32) (n:=32) (m:=15) (z:=(-8369)) (w:=(-594)) p88079x1_2 p88079x2_3
private theorem p88079x0_3 : Sum (page 88079) 0 79 1461 := join (a:=0) (n:=32) (m:=47) (z:=10424) (w:=(-8963)) p88079x0_1 p88079x1_3
private theorem r88079 : Mixed 88079 88080 := rect_one (certify (K:=140) (blocks:=79) (s:=(-620)) (t:=1461) (by decide +kernel) s88079x0_1 p88079x0_3 (by decide +kernel))
private theorem g88079 : Mixed 88080 88093 := from_sparse (skip_interval (n:=13) (w:=0x44480806081d8080a04048080e10) (by decide +kernel))
private theorem s88093x0_1 : Sum (candidate 88093) 1 140 (-600) := checked (by decide +kernel)
private theorem p88093x0_1 : Sum (page 88093) 0 32 10438 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88093x1_2 : Sum (page 88093) 32 32 (-8390) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88093x2_3 : Sum (page 88093) 64 15 (-607) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88093x1_3 : Sum (page 88093) 32 47 (-8997) := join (a:=32) (n:=32) (m:=15) (z:=(-8390)) (w:=(-607)) p88093x1_2 p88093x2_3
private theorem p88093x0_3 : Sum (page 88093) 0 79 1441 := join (a:=0) (n:=32) (m:=47) (z:=10438) (w:=(-8997)) p88093x0_1 p88093x1_3
private theorem r88093 : Mixed 88093 88094 := rect_one (certify (K:=140) (blocks:=79) (s:=(-600)) (t:=1441) (by decide +kernel) s88093x0_1 p88093x0_3 (by decide +kernel))
private theorem g88093 : Mixed 88094 88117 := from_sparse (skip_interval (n:=23) (w:=0x100a020184022020381006020282026020d8101602128800602) (by decide +kernel))
private theorem s88117x0_1 : Sum (candidate 88117) 1 140 (-531) := checked (by decide +kernel)
private theorem p88117x0_1 : Sum (page 88117) 0 32 10461 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88117x1_2 : Sum (page 88117) 32 32 (-8499) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88117x2_3 : Sum (page 88117) 64 15 (-590) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88117x1_3 : Sum (page 88117) 32 47 (-9089) := join (a:=32) (n:=32) (m:=15) (z:=(-8499)) (w:=(-590)) p88117x1_2 p88117x2_3
private theorem p88117x0_3 : Sum (page 88117) 0 79 1372 := join (a:=0) (n:=32) (m:=47) (z:=10461) (w:=(-9089)) p88117x0_1 p88117x1_3
private theorem r88117 : Mixed 88117 88118 := rect_one (certify (K:=140) (blocks:=79) (s:=(-531)) (t:=1372) (by decide +kernel) s88117x0_1 p88117x0_3 (by decide +kernel))
private theorem g88117 : Mixed 88118 88129 := from_sparse (skip_interval (n:=11) (w:=0x1001a02018100e02058201202) (by decide +kernel))
private theorem s88129x0_1 : Sum (candidate 88129) 1 140 (-511) := checked (by decide +kernel)
private theorem p88129x0_1 : Sum (page 88129) 0 32 10445 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88129x1_2 : Sum (page 88129) 32 32 (-8513) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88129x2_3 : Sum (page 88129) 64 15 (-580) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88129x1_3 : Sum (page 88129) 32 47 (-9093) := join (a:=32) (n:=32) (m:=15) (z:=(-8513)) (w:=(-580)) p88129x1_2 p88129x2_3
private theorem p88129x0_3 : Sum (page 88129) 0 79 1352 := join (a:=0) (n:=32) (m:=47) (z:=10445) (w:=(-9093)) p88129x0_1 p88129x1_3
private theorem r88129 : Mixed 88129 88130 := rect_one (certify (K:=140) (blocks:=79) (s:=(-511)) (t:=1352) (by decide +kernel) s88129x0_1 p88129x0_3 (by decide +kernel))
private theorem g88129 : Mixed 88130 88169 := from_sparse (skip_interval (n:=39) (w:=0x200602028110602018802e02638103602068220202018116a02028400602098106a02048200a020f8100602) (by decide +kernel))
private theorem s88169x0_1 : Sum (candidate 88169) 1 140 (-523) := checked (by decide +kernel)
private theorem p88169x0_1 : Sum (page 88169) 0 32 10453 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88169x1_2 : Sum (page 88169) 32 32 (-8512) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88169x2_3 : Sum (page 88169) 64 15 (-577) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88169x1_3 : Sum (page 88169) 32 47 (-9089) := join (a:=32) (n:=32) (m:=15) (z:=(-8512)) (w:=(-577)) p88169x1_2 p88169x2_3
private theorem p88169x0_3 : Sum (page 88169) 0 79 1364 := join (a:=0) (n:=32) (m:=47) (z:=10453) (w:=(-9089)) p88169x0_1 p88169x1_3
private theorem r88169 : Mixed 88169 88170 := rect_one (certify (K:=140) (blocks:=79) (s:=(-523)) (t:=1364) (by decide +kernel) s88169x0_1 p88169x0_3 (by decide +kernel))
private theorem g88169 : Mixed 88170 88177 := from_sparse (skip_interval (n:=7) (w:=0x403202048104a02) (by decide +kernel))
private theorem s88177x0_1 : Sum (candidate 88177) 1 140 (-551) := checked (by decide +kernel)
private theorem p88177x0_1 : Sum (page 88177) 0 32 10450 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88177x1_2 : Sum (page 88177) 32 32 (-8480) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88177x2_3 : Sum (page 88177) 64 15 (-578) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88177x1_3 : Sum (page 88177) 32 47 (-9058) := join (a:=32) (n:=32) (m:=15) (z:=(-8480)) (w:=(-578)) p88177x1_2 p88177x2_3
private theorem p88177x0_3 : Sum (page 88177) 0 79 1392 := join (a:=0) (n:=32) (m:=47) (z:=10450) (w:=(-9058)) p88177x0_1 p88177x1_3
private theorem r88177 : Mixed 88177 88178 := rect_one (certify (K:=140) (blocks:=79) (s:=(-551)) (t:=1392) (by decide +kernel) s88177x0_1 p88177x0_3 (by decide +kernel))
private theorem g88177 : Mixed 88178 88211 := from_sparse (skip_interval (n:=33) (w:=0x23c8400e0202810060260820b202018100a0203a0012020e8101602018214602368100602) (by decide +kernel))
private theorem s88211x0_1 : Sum (candidate 88211) 1 140 (-569) := checked (by decide +kernel)
private theorem p88211x0_1 : Sum (page 88211) 0 32 10404 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88211x1_2 : Sum (page 88211) 32 32 (-8396) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88211x2_3 : Sum (page 88211) 64 15 (-598) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88211x1_3 : Sum (page 88211) 32 47 (-8994) := join (a:=32) (n:=32) (m:=15) (z:=(-8396)) (w:=(-598)) p88211x1_2 p88211x2_3
private theorem p88211x0_3 : Sum (page 88211) 0 79 1410 := join (a:=0) (n:=32) (m:=47) (z:=10404) (w:=(-8994)) p88211x0_1 p88211x1_3
private theorem r88211 : Mixed 88211 88212 := rect_one (certify (K:=140) (blocks:=79) (s:=(-569)) (t:=1410) (by decide +kernel) s88211x0_1 p88211x0_3 (by decide +kernel))
private theorem g88211 : Mixed 88212 88223 := from_sparse (skip_interval (n:=11) (w:=0x80604178082608018082204) (by decide +kernel))
private theorem s88223x0_1 : Sum (candidate 88223) 1 140 (-554) := checked (by decide +kernel)
private theorem p88223x0_1 : Sum (page 88223) 0 32 10388 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88223x1_2 : Sum (page 88223) 32 32 (-8390) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88223x2_3 : Sum (page 88223) 64 15 (-603) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88223x1_3 : Sum (page 88223) 32 47 (-8993) := join (a:=32) (n:=32) (m:=15) (z:=(-8390)) (w:=(-603)) p88223x1_2 p88223x2_3
private theorem p88223x0_3 : Sum (page 88223) 0 79 1395 := join (a:=0) (n:=32) (m:=47) (z:=10388) (w:=(-8993)) p88223x0_1 p88223x1_3
private theorem r88223 : Mixed 88223 88224 := rect_one (certify (K:=140) (blocks:=79) (s:=(-554)) (t:=1395) (by decide +kernel) s88223x0_1 p88223x0_3 (by decide +kernel))
private theorem g88223 : Mixed 88224 88237 := from_sparse (skip_interval (n:=13) (w:=0x402808060805808a604048083220) (by decide +kernel))
private theorem s88237x0_1 : Sum (candidate 88237) 1 140 (-581) := checked (by decide +kernel)
private theorem p88237x0_1 : Sum (page 88237) 0 32 10375 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88237x1_2 : Sum (page 88237) 32 32 (-8354) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88237x2_3 : Sum (page 88237) 64 15 (-599) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88237x1_3 : Sum (page 88237) 32 47 (-8953) := join (a:=32) (n:=32) (m:=15) (z:=(-8354)) (w:=(-599)) p88237x1_2 p88237x2_3
private theorem p88237x0_3 : Sum (page 88237) 0 79 1422 := join (a:=0) (n:=32) (m:=47) (z:=10375) (w:=(-8953)) p88237x0_1 p88237x1_3
private theorem r88237 : Mixed 88237 88238 := rect_one (certify (K:=140) (blocks:=79) (s:=(-581)) (t:=1422) (by decide +kernel) s88237x0_1 p88237x0_3 (by decide +kernel))
private theorem g88237 : Mixed 88238 88241 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s88241x0_1 : Sum (candidate 88241) 1 140 (-595) := checked (by decide +kernel)
private theorem p88241x0_1 : Sum (page 88241) 0 32 10391 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88241x1_2 : Sum (page 88241) 32 32 (-8359) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88241x2_3 : Sum (page 88241) 64 15 (-596) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88241x1_3 : Sum (page 88241) 32 47 (-8955) := join (a:=32) (n:=32) (m:=15) (z:=(-8359)) (w:=(-596)) p88241x1_2 p88241x2_3
private theorem p88241x0_3 : Sum (page 88241) 0 79 1436 := join (a:=0) (n:=32) (m:=47) (z:=10391) (w:=(-8955)) p88241x0_1 p88241x1_3
private theorem r88241 : Mixed 88241 88242 := rect_one (certify (K:=140) (blocks:=79) (s:=(-595)) (t:=1436) (by decide +kernel) s88241x0_1 p88241x0_3 (by decide +kernel))
private theorem g88241 : Mixed 88242 88259 := from_sparse (skip_interval (n:=17) (w:=0x2019000a02058100602188202202048109e02) (by decide +kernel))
private theorem s88259x0_1 : Sum (candidate 88259) 1 140 (-613) := checked (by decide +kernel)
private theorem p88259x0_1 : Sum (page 88259) 0 32 10430 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88259x1_2 : Sum (page 88259) 32 32 (-8367) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88259x2_3 : Sum (page 88259) 64 15 (-609) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88259x1_3 : Sum (page 88259) 32 47 (-8976) := join (a:=32) (n:=32) (m:=15) (z:=(-8367)) (w:=(-609)) p88259x1_2 p88259x2_3
private theorem p88259x0_3 : Sum (page 88259) 0 79 1454 := join (a:=0) (n:=32) (m:=47) (z:=10430) (w:=(-8976)) p88259x0_1 p88259x1_3
private theorem r88259 : Mixed 88259 88260 := rect_one (certify (K:=140) (blocks:=79) (s:=(-613)) (t:=1454) (by decide +kernel) s88259x0_1 p88259x0_3 (by decide +kernel))
private theorem g88259 : Mixed 88260 88261 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s88261x0_1 : Sum (candidate 88261) 1 140 (-609) := checked (by decide +kernel)
private theorem p88261x0_1 : Sum (page 88261) 0 32 10430 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88261x1_2 : Sum (page 88261) 32 32 (-8360) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88261x2_3 : Sum (page 88261) 64 15 (-620) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88261x1_3 : Sum (page 88261) 32 47 (-8980) := join (a:=32) (n:=32) (m:=15) (z:=(-8360)) (w:=(-620)) p88261x1_2 p88261x2_3
private theorem p88261x0_3 : Sum (page 88261) 0 79 1450 := join (a:=0) (n:=32) (m:=47) (z:=10430) (w:=(-8980)) p88261x0_1 p88261x1_3
private theorem r88261 : Mixed 88261 88262 := rect_one (certify (K:=140) (blocks:=79) (s:=(-609)) (t:=1450) (by decide +kernel) s88261x0_1 p88261x0_3 (by decide +kernel))
private theorem g88261 : Mixed 88262 88289 := from_sparse (skip_interval (n:=27) (w:=0x800602028101a0204820560203810060214840ce02018107a02028203602) (by decide +kernel))
private theorem s88289x0_1 : Sum (candidate 88289) 1 140 (-621) := checked (by decide +kernel)
private theorem p88289x0_1 : Sum (page 88289) 0 32 10470 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88289x1_2 : Sum (page 88289) 32 32 (-8355) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88289x2_3 : Sum (page 88289) 64 15 (-653) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88289x1_3 : Sum (page 88289) 32 47 (-9008) := join (a:=32) (n:=32) (m:=15) (z:=(-8355)) (w:=(-653)) p88289x1_2 p88289x2_3
private theorem p88289x0_3 : Sum (page 88289) 0 79 1462 := join (a:=0) (n:=32) (m:=47) (z:=10470) (w:=(-9008)) p88289x0_1 p88289x1_3
private theorem r88289 : Mixed 88289 88290 := rect_one (certify (K:=140) (blocks:=79) (s:=(-621)) (t:=1462) (by decide +kernel) s88289x0_1 p88289x0_3 (by decide +kernel))
private theorem g88289 : Mixed 88290 88301 := from_sparse (skip_interval (n:=11) (w:=0x101202058200a02018100e02) (by decide +kernel))
private theorem s88301x0_1 : Sum (candidate 88301) 1 139 (-594) := checked (by decide +kernel)
private theorem p88301x0_1 : Sum (page 88301) 0 32 10431 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88301x1_2 : Sum (page 88301) 32 32 (-8354) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88301x2_3 : Sum (page 88301) 64 15 (-648) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88301x1_3 : Sum (page 88301) 32 47 (-9002) := join (a:=32) (n:=32) (m:=15) (z:=(-8354)) (w:=(-648)) p88301x1_2 p88301x2_3
private theorem p88301x0_3 : Sum (page 88301) 0 79 1429 := join (a:=0) (n:=32) (m:=47) (z:=10431) (w:=(-9002)) p88301x0_1 p88301x1_3
private theorem r88301 : Mixed 88301 88302 := rect_one (certify (K:=139) (blocks:=79) (s:=(-594)) (t:=1429) (by decide +kernel) s88301x0_1 p88301x0_3 (by decide +kernel))
private theorem g88301 : Mixed 88302 88321 := from_sparse (skip_interval (n:=19) (w:=0x4000e020d8100a0217820060206811d20201841c602) (by decide +kernel))
private theorem s88321x0_1 : Sum (candidate 88321) 1 139 (-612) := checked (by decide +kernel)
private theorem p88321x0_1 : Sum (page 88321) 0 32 10393 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88321x1_2 : Sum (page 88321) 32 32 (-8298) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88321x2_3 : Sum (page 88321) 64 15 (-648) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88321x1_3 : Sum (page 88321) 32 47 (-8946) := join (a:=32) (n:=32) (m:=15) (z:=(-8298)) (w:=(-648)) p88321x1_2 p88321x2_3
private theorem p88321x0_3 : Sum (page 88321) 0 79 1447 := join (a:=0) (n:=32) (m:=47) (z:=10393) (w:=(-8946)) p88321x0_1 p88321x1_3
private theorem r88321 : Mixed 88321 88322 := rect_one (certify (K:=139) (blocks:=79) (s:=(-612)) (t:=1447) (by decide +kernel) s88321x0_1 p88321x0_3 (by decide +kernel))
private theorem g88321 : Mixed 88322 88327 := from_sparse (skip_interval (n:=5) (w:=0x20c8100602) (by decide +kernel))
private theorem s88327x0_1 : Sum (candidate 88327) 1 139 (-592) := checked (by decide +kernel)
private theorem p88327x0_1 : Sum (page 88327) 0 32 10397 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88327x1_2 : Sum (page 88327) 32 32 (-8325) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88327x2_3 : Sum (page 88327) 64 15 (-645) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88327x1_3 : Sum (page 88327) 32 47 (-8970) := join (a:=32) (n:=32) (m:=15) (z:=(-8325)) (w:=(-645)) p88327x1_2 p88327x2_3
private theorem p88327x0_3 : Sum (page 88327) 0 79 1427 := join (a:=0) (n:=32) (m:=47) (z:=10397) (w:=(-8970)) p88327x0_1 p88327x1_3
private theorem r88327 : Mixed 88327 88328 := rect_one (certify (K:=139) (blocks:=79) (s:=(-592)) (t:=1427) (by decide +kernel) s88327x0_1 p88327x0_3 (by decide +kernel))
private theorem g88327 : Mixed 88328 88337 := from_sparse (skip_interval (n:=9) (w:=0x10048080e04098080608) (by decide +kernel))
private theorem s88337x0_1 : Sum (candidate 88337) 1 139 (-571) := checked (by decide +kernel)
private theorem p88337x0_1 : Sum (page 88337) 0 32 10375 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88337x1_2 : Sum (page 88337) 32 32 (-8334) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88337x2_3 : Sum (page 88337) 64 15 (-635) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88337x1_3 : Sum (page 88337) 32 47 (-8969) := join (a:=32) (n:=32) (m:=15) (z:=(-8334)) (w:=(-635)) p88337x1_2 p88337x2_3
private theorem p88337x0_3 : Sum (page 88337) 0 79 1406 := join (a:=0) (n:=32) (m:=47) (z:=10375) (w:=(-8969)) p88337x0_1 p88337x1_3
private theorem r88337 : Mixed 88337 88338 := rect_one (certify (K:=139) (blocks:=79) (s:=(-571)) (t:=1406) (by decide +kernel) s88337x0_1 p88337x0_3 (by decide +kernel))
private theorem g88337 : Mixed 88338 88339 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s88339x0_1 : Sum (candidate 88339) 1 139 (-569) := checked (by decide +kernel)
private theorem p88339x0_1 : Sum (page 88339) 0 32 10389 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88339x1_2 : Sum (page 88339) 32 32 (-8342) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88339x2_3 : Sum (page 88339) 64 15 (-643) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88339x1_3 : Sum (page 88339) 32 47 (-8985) := join (a:=32) (n:=32) (m:=15) (z:=(-8342)) (w:=(-643)) p88339x1_2 p88339x2_3
private theorem p88339x0_3 : Sum (page 88339) 0 79 1404 := join (a:=0) (n:=32) (m:=47) (z:=10389) (w:=(-8985)) p88339x0_1 p88339x1_3
private theorem r88339 : Mixed 88339 88340 := rect_one (certify (K:=139) (blocks:=79) (s:=(-569)) (t:=1404) (by decide +kernel) s88339x0_1 p88339x0_3 (by decide +kernel))
private theorem g88339 : Mixed 88340 88379 := from_sparse (skip_interval (n:=39) (w:=0x806083e8088604288082610308080604058080e08018092a040280812201a8082204018080a08538080604) (by decide +kernel))
private theorem s88379x0_1 : Sum (candidate 88379) 1 139 (-490) := checked (by decide +kernel)
private theorem p88379x0_1 : Sum (page 88379) 0 32 10395 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88379x1_2 : Sum (page 88379) 32 32 (-8394) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88379x2_3 : Sum (page 88379) 64 15 (-676) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88379x1_3 : Sum (page 88379) 32 47 (-9070) := join (a:=32) (n:=32) (m:=15) (z:=(-8394)) (w:=(-676)) p88379x1_2 p88379x2_3
private theorem p88379x0_3 : Sum (page 88379) 0 79 1325 := join (a:=0) (n:=32) (m:=47) (z:=10395) (w:=(-9070)) p88379x0_1 p88379x1_3
private theorem r88379 : Mixed 88379 88380 := rect_one (certify (K:=139) (blocks:=79) (s:=(-490)) (t:=1325) (by decide +kernel) s88379x0_1 p88379x0_3 (by decide +kernel))
private theorem g88379 : Mixed 88380 88397 := from_sparse (skip_interval (n:=17) (w:=0x4018084a084e8081204548080a40018083e04) (by decide +kernel))
private theorem s88397x0_1 : Sum (candidate 88397) 1 139 (-504) := checked (by decide +kernel)
private theorem p88397x0_1 : Sum (page 88397) 0 32 10427 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88397x1_2 : Sum (page 88397) 32 32 (-8427) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88397x2_3 : Sum (page 88397) 64 15 (-661) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88397x1_3 : Sum (page 88397) 32 47 (-9088) := join (a:=32) (n:=32) (m:=15) (z:=(-8427)) (w:=(-661)) p88397x1_2 p88397x2_3
private theorem p88397x0_3 : Sum (page 88397) 0 79 1339 := join (a:=0) (n:=32) (m:=47) (z:=10427) (w:=(-9088)) p88397x0_1 p88397x1_3
private theorem r88397 : Mixed 88397 88398 := rect_one (certify (K:=139) (blocks:=79) (s:=(-504)) (t:=1339) (by decide +kernel) s88397x0_1 p88397x0_3 (by decide +kernel))
private theorem g88397 : Mixed 88398 88411 := from_sparse (skip_interval (n:=13) (w:=0x2698201202028100e0201840da02) (by decide +kernel))
private theorem s88411x0_1 : Sum (candidate 88411) 1 139 (-522) := checked (by decide +kernel)
private theorem p88411x0_1 : Sum (page 88411) 0 32 10412 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88411x1_2 : Sum (page 88411) 32 32 (-8402) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88411x2_3 : Sum (page 88411) 64 15 (-653) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88411x1_3 : Sum (page 88411) 32 47 (-9055) := join (a:=32) (n:=32) (m:=15) (z:=(-8402)) (w:=(-653)) p88411x1_2 p88411x2_3
private theorem p88411x0_3 : Sum (page 88411) 0 79 1357 := join (a:=0) (n:=32) (m:=47) (z:=10412) (w:=(-9055)) p88411x0_1 p88411x1_3
private theorem r88411 : Mixed 88411 88412 := rect_one (certify (K:=139) (blocks:=79) (s:=(-522)) (t:=1357) (by decide +kernel) s88411x0_1 p88411x0_3 (by decide +kernel))
private theorem g88411 : Mixed 88412 88423 := from_sparse (skip_interval (n:=11) (w:=0x83a04018080e20028080604) (by decide +kernel))
private theorem s88423x0_1 : Sum (candidate 88423) 1 139 (-484) := checked (by decide +kernel)
private theorem p88423x0_1 : Sum (page 88423) 0 32 10405 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88423x1_2 : Sum (page 88423) 32 32 (-8452) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88423x2_3 : Sum (page 88423) 64 15 (-634) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88423x1_3 : Sum (page 88423) 32 47 (-9086) := join (a:=32) (n:=32) (m:=15) (z:=(-8452)) (w:=(-634)) p88423x1_2 p88423x2_3
private theorem p88423x0_3 : Sum (page 88423) 0 79 1319 := join (a:=0) (n:=32) (m:=47) (z:=10405) (w:=(-9086)) p88423x0_1 p88423x1_3
private theorem r88423 : Mixed 88423 88424 := rect_one (certify (K:=139) (blocks:=79) (s:=(-484)) (t:=1319) (by decide +kernel) s88423x0_1 p88423x0_3 (by decide +kernel))
private theorem g88423 : Mixed 88424 88427 := from_sparse (skip_interval (n:=3) (w:=0x83608) (by decide +kernel))
private theorem s88427x0_1 : Sum (candidate 88427) 1 139 (-485) := checked (by decide +kernel)
private theorem p88427x0_1 : Sum (page 88427) 0 32 10403 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88427x1_2 : Sum (page 88427) 32 32 (-8449) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88427x2_3 : Sum (page 88427) 64 15 (-634) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88427x1_3 : Sum (page 88427) 32 47 (-9083) := join (a:=32) (n:=32) (m:=15) (z:=(-8449)) (w:=(-634)) p88427x1_2 p88427x2_3
private theorem p88427x0_3 : Sum (page 88427) 0 79 1320 := join (a:=0) (n:=32) (m:=47) (z:=10403) (w:=(-9083)) p88427x0_1 p88427x1_3
private theorem r88427 : Mixed 88427 88428 := rect_one (certify (K:=139) (blocks:=79) (s:=(-485)) (t:=1320) (by decide +kernel) s88427x0_1 p88427x0_3 (by decide +kernel))
private theorem g88427 : Mixed 88428 88463 := from_sparse (skip_interval (n:=35) (w:=0x81204038086a08018098a043c8080680788080a04048087608068080604028097e10018081604) (by decide +kernel))
private theorem s88463x0_1 : Sum (candidate 88463) 1 139 (-534) := checked (by decide +kernel)
private theorem p88463x0_1 : Sum (page 88463) 0 32 10404 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88463x1_2 : Sum (page 88463) 32 32 (-8403) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88463x2_3 : Sum (page 88463) 64 15 (-632) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88463x1_3 : Sum (page 88463) 32 47 (-9035) := join (a:=32) (n:=32) (m:=15) (z:=(-8403)) (w:=(-632)) p88463x1_2 p88463x2_3
private theorem p88463x0_3 : Sum (page 88463) 0 79 1369 := join (a:=0) (n:=32) (m:=47) (z:=10404) (w:=(-9035)) p88463x0_1 p88463x1_3
private theorem r88463 : Mixed 88463 88464 := rect_one (certify (K:=139) (blocks:=79) (s:=(-534)) (t:=1369) (by decide +kernel) s88463x0_1 p88463x0_3 (by decide +kernel))
private theorem g88463 : Mixed 88464 88469 := from_sparse (skip_interval (n:=5) (w:=0x4018080a10) (by decide +kernel))
private theorem s88469x0_1 : Sum (candidate 88469) 1 139 (-509) := checked (by decide +kernel)
private theorem p88469x0_1 : Sum (page 88469) 0 32 10373 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88469x1_2 : Sum (page 88469) 32 32 (-8386) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88469x2_3 : Sum (page 88469) 64 15 (-643) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88469x1_3 : Sum (page 88469) 32 47 (-9029) := join (a:=32) (n:=32) (m:=15) (z:=(-8386)) (w:=(-643)) p88469x1_2 p88469x2_3
private theorem p88469x0_3 : Sum (page 88469) 0 79 1344 := join (a:=0) (n:=32) (m:=47) (z:=10373) (w:=(-9029)) p88469x0_1 p88469x1_3
private theorem r88469 : Mixed 88469 88470 := rect_one (certify (K:=139) (blocks:=79) (s:=(-509)) (t:=1344) (by decide +kernel) s88469x0_1 p88469x0_3 (by decide +kernel))
private theorem g88469 : Mixed 88470 88471 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s88471x0_1 : Sum (candidate 88471) 1 139 (-511) := checked (by decide +kernel)
private theorem p88471x0_1 : Sum (page 88471) 0 32 10374 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88471x1_2 : Sum (page 88471) 32 32 (-8391) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88471x2_3 : Sum (page 88471) 64 15 (-637) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88471x1_3 : Sum (page 88471) 32 47 (-9028) := join (a:=32) (n:=32) (m:=15) (z:=(-8391)) (w:=(-637)) p88471x1_2 p88471x2_3
private theorem p88471x0_3 : Sum (page 88471) 0 79 1346 := join (a:=0) (n:=32) (m:=47) (z:=10374) (w:=(-9028)) p88471x0_1 p88471x1_3
private theorem r88471 : Mixed 88471 88472 := rect_one (certify (K:=139) (blocks:=79) (s:=(-511)) (t:=1346) (by decide +kernel) s88471x0_1 p88471x0_3 (by decide +kernel))
private theorem g88471 : Mixed 88472 88493 := from_sparse (skip_interval (n:=21) (w:=0x401808d608038080604098082e200d808ce040c8080608) (by decide +kernel))
private theorem s88493x0_1 : Sum (candidate 88493) 1 139 (-525) := checked (by decide +kernel)
private theorem p88493x0_1 : Sum (page 88493) 0 32 10380 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88493x1_2 : Sum (page 88493) 32 32 (-8381) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88493x2_3 : Sum (page 88493) 64 15 (-639) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88493x1_3 : Sum (page 88493) 32 47 (-9020) := join (a:=32) (n:=32) (m:=15) (z:=(-8381)) (w:=(-639)) p88493x1_2 p88493x2_3
private theorem p88493x0_3 : Sum (page 88493) 0 79 1360 := join (a:=0) (n:=32) (m:=47) (z:=10380) (w:=(-9020)) p88493x0_1 p88493x1_3
private theorem r88493 : Mixed 88493 88494 := rect_one (certify (K:=139) (blocks:=79) (s:=(-525)) (t:=1360) (by decide +kernel) s88493x0_1 p88493x0_3 (by decide +kernel))
private theorem g88493 : Mixed 88494 88499 := from_sparse (skip_interval (n:=5) (w:=0x2048400a02) (by decide +kernel))
private theorem s88499x0_1 : Sum (candidate 88499) 1 139 (-527) := checked (by decide +kernel)
private theorem p88499x0_1 : Sum (page 88499) 0 32 10383 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88499x1_2 : Sum (page 88499) 32 32 (-8383) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88499x2_3 : Sum (page 88499) 64 15 (-638) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88499x1_3 : Sum (page 88499) 32 47 (-9021) := join (a:=32) (n:=32) (m:=15) (z:=(-8383)) (w:=(-638)) p88499x1_2 p88499x2_3
private theorem p88499x0_3 : Sum (page 88499) 0 79 1362 := join (a:=0) (n:=32) (m:=47) (z:=10383) (w:=(-9021)) p88499x0_1 p88499x1_3
private theorem r88499 : Mixed 88499 88500 := rect_one (certify (K:=139) (blocks:=79) (s:=(-527)) (t:=1362) (by decide +kernel) s88499x0_1 p88499x0_3 (by decide +kernel))
private theorem g88499 : Mixed 88500 88513 := from_sparse (skip_interval (n:=13) (w:=0x401e8080604218080a08018080e04) (by decide +kernel))
private theorem s88513x0_1 : Sum (candidate 88513) 1 139 (-562) := checked (by decide +kernel)
private theorem p88513x0_1 : Sum (page 88513) 0 32 10425 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88513x1_2 : Sum (page 88513) 32 32 (-8363) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88513x2_3 : Sum (page 88513) 64 15 (-665) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88513x1_3 : Sum (page 88513) 32 47 (-9028) := join (a:=32) (n:=32) (m:=15) (z:=(-8363)) (w:=(-665)) p88513x1_2 p88513x2_3
private theorem p88513x0_3 : Sum (page 88513) 0 79 1397 := join (a:=0) (n:=32) (m:=47) (z:=10425) (w:=(-9028)) p88513x0_1 p88513x1_3
private theorem r88513 : Mixed 88513 88514 := rect_one (certify (K:=139) (blocks:=79) (s:=(-562)) (t:=1397) (by decide +kernel) s88513x0_1 p88513x0_3 (by decide +kernel))
private theorem g88513 : Mixed 88514 88523 := from_sparse (skip_interval (n:=9) (w:=0x2018202202058101202) (by decide +kernel))
private theorem s88523x0_1 : Sum (candidate 88523) 1 139 (-595) := checked (by decide +kernel)
private theorem p88523x0_1 : Sum (page 88523) 0 32 10411 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88523x1_2 : Sum (page 88523) 32 32 (-8311) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88523x2_3 : Sum (page 88523) 64 15 (-670) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88523x1_3 : Sum (page 88523) 32 47 (-8981) := join (a:=32) (n:=32) (m:=15) (z:=(-8311)) (w:=(-670)) p88523x1_2 p88523x2_3
private theorem p88523x0_3 : Sum (page 88523) 0 79 1430 := join (a:=0) (n:=32) (m:=47) (z:=10411) (w:=(-8981)) p88523x0_1 p88523x1_3
private theorem r88523 : Mixed 88523 88524 := rect_one (certify (K:=139) (blocks:=79) (s:=(-595)) (t:=1430) (by decide +kernel) s88523x0_1 p88523x0_3 (by decide +kernel))
private theorem g88523 : Mixed 88524 88547 := from_sparse (skip_interval (n:=23) (w:=0x80620188084a04018083a0802808a2046f8080e10018083204) (by decide +kernel))
private theorem s88547x0_1 : Sum (candidate 88547) 1 139 (-608) := checked (by decide +kernel)
private theorem p88547x0_1 : Sum (page 88547) 0 32 10431 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88547x1_2 : Sum (page 88547) 32 32 (-8348) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88547x2_3 : Sum (page 88547) 64 15 (-640) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88547x1_3 : Sum (page 88547) 32 47 (-8988) := join (a:=32) (n:=32) (m:=15) (z:=(-8348)) (w:=(-640)) p88547x1_2 p88547x2_3
private theorem p88547x0_3 : Sum (page 88547) 0 79 1443 := join (a:=0) (n:=32) (m:=47) (z:=10431) (w:=(-8988)) p88547x0_1 p88547x1_3
private theorem r88547 : Mixed 88547 88548 := rect_one (certify (K:=139) (blocks:=79) (s:=(-608)) (t:=1443) (by decide +kernel) s88547x0_1 p88547x0_3 (by decide +kernel))
private theorem g88547 : Mixed 88548 88589 := from_sparse (skip_interval (n:=41) (w:=0x40d8080a080580806048d808caad018082e040380812080f8080a04018081610098080604028082208048089204) (by decide +kernel))
private theorem s88589x0_1 : Sum (candidate 88589) 1 139 (-584) := checked (by decide +kernel)
private theorem p88589x0_1 : Sum (page 88589) 0 32 10368 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88589x1_2 : Sum (page 88589) 32 32 (-8349) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88589x2_3 : Sum (page 88589) 64 15 (-600) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88589x1_3 : Sum (page 88589) 32 47 (-8949) := join (a:=32) (n:=32) (m:=15) (z:=(-8349)) (w:=(-600)) p88589x1_2 p88589x2_3
private theorem p88589x0_3 : Sum (page 88589) 0 79 1419 := join (a:=0) (n:=32) (m:=47) (z:=10368) (w:=(-8949)) p88589x0_1 p88589x1_3
private theorem r88589 : Mixed 88589 88590 := rect_one (certify (K:=139) (blocks:=79) (s:=(-584)) (t:=1419) (by decide +kernel) s88589x0_1 p88589x0_3 (by decide +kernel))
private theorem g88589 : Mixed 88590 88591 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s88591x0_1 : Sum (candidate 88591) 1 139 (-597) := checked (by decide +kernel)
private theorem p88591x0_1 : Sum (page 88591) 0 32 10379 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88591x1_2 : Sum (page 88591) 32 32 (-8345) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88591x2_3 : Sum (page 88591) 64 15 (-602) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88591x1_3 : Sum (page 88591) 32 47 (-8947) := join (a:=32) (n:=32) (m:=15) (z:=(-8345)) (w:=(-602)) p88591x1_2 p88591x2_3
private theorem p88591x0_3 : Sum (page 88591) 0 79 1432 := join (a:=0) (n:=32) (m:=47) (z:=10379) (w:=(-8947)) p88591x0_1 p88591x1_3
private theorem r88591 : Mixed 88591 88592 := rect_one (certify (K:=139) (blocks:=79) (s:=(-597)) (t:=1432) (by decide +kernel) s88591x0_1 p88591x0_3 (by decide +kernel))
private theorem g88591 : Mixed 88592 88607 := from_sparse (skip_interval (n:=15) (w:=0x812047d8085208018082604028080610) (by decide +kernel))
private theorem s88607x0_1 : Sum (candidate 88607) 1 139 (-563) := checked (by decide +kernel)
private theorem p88607x0_1 : Sum (page 88607) 0 32 10388 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88607x1_2 : Sum (page 88607) 32 32 (-8405) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88607x2_3 : Sum (page 88607) 64 15 (-585) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p88607x1_3 : Sum (page 88607) 32 47 (-8990) := join (a:=32) (n:=32) (m:=15) (z:=(-8405)) (w:=(-585)) p88607x1_2 p88607x2_3
private theorem p88607x0_3 : Sum (page 88607) 0 79 1398 := join (a:=0) (n:=32) (m:=47) (z:=10388) (w:=(-8990)) p88607x0_1 p88607x1_3
private theorem r88607 : Mixed 88607 88608 := rect_one (certify (K:=139) (blocks:=79) (s:=(-563)) (t:=1398) (by decide +kernel) s88607x0_1 p88607x0_3 (by decide +kernel))
private theorem g88607 : Mixed 88608 88609 := from_sparse (skip_interval (n:=1) (w:=0x20) (by decide +kernel))
private theorem h0_1 : Mixed 87917 87918 := r87917
private theorem h1_2 : Mixed 87918 87931 := g87917
private theorem h2_3 : Mixed 87931 87932 := r87931
private theorem h1_3 : Mixed 87918 87932 := mixed_join (b:=87931) h1_2 h2_3
private theorem h0_3 : Mixed 87917 87932 := mixed_join (b:=87918) h0_1 h1_3
private theorem h3_4 : Mixed 87932 87943 := g87931
private theorem h4_5 : Mixed 87943 87944 := r87943
private theorem h5_6 : Mixed 87944 87959 := g87943
private theorem h4_6 : Mixed 87943 87959 := mixed_join (b:=87944) h4_5 h5_6
private theorem h3_6 : Mixed 87932 87959 := mixed_join (b:=87943) h3_4 h4_6
private theorem h0_6 : Mixed 87917 87959 := mixed_join (b:=87932) h0_3 h3_6
private theorem h6_7 : Mixed 87959 87960 := r87959
private theorem h7_8 : Mixed 87960 87961 := g87959
private theorem h8_9 : Mixed 87961 87962 := r87961
private theorem h7_9 : Mixed 87960 87962 := mixed_join (b:=87961) h7_8 h8_9
private theorem h6_9 : Mixed 87959 87962 := mixed_join (b:=87960) h6_7 h7_9
private theorem h9_10 : Mixed 87962 87973 := g87961
private theorem h10_11 : Mixed 87973 87974 := r87973
private theorem h11_12 : Mixed 87974 87977 := g87973
private theorem h10_12 : Mixed 87973 87977 := mixed_join (b:=87974) h10_11 h11_12
private theorem h9_12 : Mixed 87962 87977 := mixed_join (b:=87973) h9_10 h10_12
private theorem h6_12 : Mixed 87959 87977 := mixed_join (b:=87962) h6_9 h9_12
private theorem h0_12 : Mixed 87917 87977 := mixed_join (b:=87959) h0_6 h6_12
private theorem h12_13 : Mixed 87977 87978 := r87977
private theorem h13_14 : Mixed 87978 87991 := g87977
private theorem h14_15 : Mixed 87991 87992 := r87991
private theorem h13_15 : Mixed 87978 87992 := mixed_join (b:=87991) h13_14 h14_15
private theorem h12_15 : Mixed 87977 87992 := mixed_join (b:=87978) h12_13 h13_15
private theorem h15_16 : Mixed 87992 88001 := g87991
private theorem h16_17 : Mixed 88001 88002 := r88001
private theorem h17_18 : Mixed 88002 88003 := g88001
private theorem h16_18 : Mixed 88001 88003 := mixed_join (b:=88002) h16_17 h17_18
private theorem h15_18 : Mixed 87992 88003 := mixed_join (b:=88001) h15_16 h16_18
private theorem h12_18 : Mixed 87977 88003 := mixed_join (b:=87992) h12_15 h15_18
private theorem h18_19 : Mixed 88003 88004 := r88003
private theorem h19_20 : Mixed 88004 88007 := g88003
private theorem h20_21 : Mixed 88007 88008 := r88007
private theorem h19_21 : Mixed 88004 88008 := mixed_join (b:=88007) h19_20 h20_21
private theorem h18_21 : Mixed 88003 88008 := mixed_join (b:=88004) h18_19 h19_21
private theorem h21_22 : Mixed 88008 88019 := g88007
private theorem h22_23 : Mixed 88019 88020 := r88019
private theorem h23_24 : Mixed 88020 88037 := g88019
private theorem h22_24 : Mixed 88019 88037 := mixed_join (b:=88020) h22_23 h23_24
private theorem h21_24 : Mixed 88008 88037 := mixed_join (b:=88019) h21_22 h22_24
private theorem h18_24 : Mixed 88003 88037 := mixed_join (b:=88008) h18_21 h21_24
private theorem h12_24 : Mixed 87977 88037 := mixed_join (b:=88003) h12_18 h18_24
private theorem h0_24 : Mixed 87917 88037 := mixed_join (b:=87977) h0_12 h12_24
private theorem h24_25 : Mixed 88037 88038 := r88037
private theorem h25_26 : Mixed 88038 88069 := g88037
private theorem h26_27 : Mixed 88069 88070 := r88069
private theorem h25_27 : Mixed 88038 88070 := mixed_join (b:=88069) h25_26 h26_27
private theorem h24_27 : Mixed 88037 88070 := mixed_join (b:=88038) h24_25 h25_27
private theorem h27_28 : Mixed 88070 88079 := g88069
private theorem h28_29 : Mixed 88079 88080 := r88079
private theorem h29_30 : Mixed 88080 88093 := g88079
private theorem h28_30 : Mixed 88079 88093 := mixed_join (b:=88080) h28_29 h29_30
private theorem h27_30 : Mixed 88070 88093 := mixed_join (b:=88079) h27_28 h28_30
private theorem h24_30 : Mixed 88037 88093 := mixed_join (b:=88070) h24_27 h27_30
private theorem h30_31 : Mixed 88093 88094 := r88093
private theorem h31_32 : Mixed 88094 88117 := g88093
private theorem h32_33 : Mixed 88117 88118 := r88117
private theorem h31_33 : Mixed 88094 88118 := mixed_join (b:=88117) h31_32 h32_33
private theorem h30_33 : Mixed 88093 88118 := mixed_join (b:=88094) h30_31 h31_33
private theorem h33_34 : Mixed 88118 88129 := g88117
private theorem h34_35 : Mixed 88129 88130 := r88129
private theorem h35_36 : Mixed 88130 88169 := g88129
private theorem h34_36 : Mixed 88129 88169 := mixed_join (b:=88130) h34_35 h35_36
private theorem h33_36 : Mixed 88118 88169 := mixed_join (b:=88129) h33_34 h34_36
private theorem h30_36 : Mixed 88093 88169 := mixed_join (b:=88118) h30_33 h33_36
private theorem h24_36 : Mixed 88037 88169 := mixed_join (b:=88093) h24_30 h30_36
private theorem h36_37 : Mixed 88169 88170 := r88169
private theorem h37_38 : Mixed 88170 88177 := g88169
private theorem h38_39 : Mixed 88177 88178 := r88177
private theorem h37_39 : Mixed 88170 88178 := mixed_join (b:=88177) h37_38 h38_39
private theorem h36_39 : Mixed 88169 88178 := mixed_join (b:=88170) h36_37 h37_39
private theorem h39_40 : Mixed 88178 88211 := g88177
private theorem h40_41 : Mixed 88211 88212 := r88211
private theorem h41_42 : Mixed 88212 88223 := g88211
private theorem h40_42 : Mixed 88211 88223 := mixed_join (b:=88212) h40_41 h41_42
private theorem h39_42 : Mixed 88178 88223 := mixed_join (b:=88211) h39_40 h40_42
private theorem h36_42 : Mixed 88169 88223 := mixed_join (b:=88178) h36_39 h39_42
private theorem h42_43 : Mixed 88223 88224 := r88223
private theorem h43_44 : Mixed 88224 88237 := g88223
private theorem h44_45 : Mixed 88237 88238 := r88237
private theorem h43_45 : Mixed 88224 88238 := mixed_join (b:=88237) h43_44 h44_45
private theorem h42_45 : Mixed 88223 88238 := mixed_join (b:=88224) h42_43 h43_45
private theorem h45_46 : Mixed 88238 88241 := g88237
private theorem h46_47 : Mixed 88241 88242 := r88241
private theorem h47_48 : Mixed 88242 88259 := g88241
private theorem h46_48 : Mixed 88241 88259 := mixed_join (b:=88242) h46_47 h47_48
private theorem h45_48 : Mixed 88238 88259 := mixed_join (b:=88241) h45_46 h46_48
private theorem h42_48 : Mixed 88223 88259 := mixed_join (b:=88238) h42_45 h45_48
private theorem h36_48 : Mixed 88169 88259 := mixed_join (b:=88223) h36_42 h42_48
private theorem h24_48 : Mixed 88037 88259 := mixed_join (b:=88169) h24_36 h36_48
private theorem h0_48 : Mixed 87917 88259 := mixed_join (b:=88037) h0_24 h24_48
private theorem h48_49 : Mixed 88259 88260 := r88259
private theorem h49_50 : Mixed 88260 88261 := g88259
private theorem h50_51 : Mixed 88261 88262 := r88261
private theorem h49_51 : Mixed 88260 88262 := mixed_join (b:=88261) h49_50 h50_51
private theorem h48_51 : Mixed 88259 88262 := mixed_join (b:=88260) h48_49 h49_51
private theorem h51_52 : Mixed 88262 88289 := g88261
private theorem h52_53 : Mixed 88289 88290 := r88289
private theorem h53_54 : Mixed 88290 88301 := g88289
private theorem h52_54 : Mixed 88289 88301 := mixed_join (b:=88290) h52_53 h53_54
private theorem h51_54 : Mixed 88262 88301 := mixed_join (b:=88289) h51_52 h52_54
private theorem h48_54 : Mixed 88259 88301 := mixed_join (b:=88262) h48_51 h51_54
private theorem h54_55 : Mixed 88301 88302 := r88301
private theorem h55_56 : Mixed 88302 88321 := g88301
private theorem h56_57 : Mixed 88321 88322 := r88321
private theorem h55_57 : Mixed 88302 88322 := mixed_join (b:=88321) h55_56 h56_57
private theorem h54_57 : Mixed 88301 88322 := mixed_join (b:=88302) h54_55 h55_57
private theorem h57_58 : Mixed 88322 88327 := g88321
private theorem h58_59 : Mixed 88327 88328 := r88327
private theorem h59_60 : Mixed 88328 88337 := g88327
private theorem h58_60 : Mixed 88327 88337 := mixed_join (b:=88328) h58_59 h59_60
private theorem h57_60 : Mixed 88322 88337 := mixed_join (b:=88327) h57_58 h58_60
private theorem h54_60 : Mixed 88301 88337 := mixed_join (b:=88322) h54_57 h57_60
private theorem h48_60 : Mixed 88259 88337 := mixed_join (b:=88301) h48_54 h54_60
private theorem h60_61 : Mixed 88337 88338 := r88337
private theorem h61_62 : Mixed 88338 88339 := g88337
private theorem h62_63 : Mixed 88339 88340 := r88339
private theorem h61_63 : Mixed 88338 88340 := mixed_join (b:=88339) h61_62 h62_63
private theorem h60_63 : Mixed 88337 88340 := mixed_join (b:=88338) h60_61 h61_63
private theorem h63_64 : Mixed 88340 88379 := g88339
private theorem h64_65 : Mixed 88379 88380 := r88379
private theorem h65_66 : Mixed 88380 88397 := g88379
private theorem h64_66 : Mixed 88379 88397 := mixed_join (b:=88380) h64_65 h65_66
private theorem h63_66 : Mixed 88340 88397 := mixed_join (b:=88379) h63_64 h64_66
private theorem h60_66 : Mixed 88337 88397 := mixed_join (b:=88340) h60_63 h63_66
private theorem h66_67 : Mixed 88397 88398 := r88397
private theorem h67_68 : Mixed 88398 88411 := g88397
private theorem h68_69 : Mixed 88411 88412 := r88411
private theorem h67_69 : Mixed 88398 88412 := mixed_join (b:=88411) h67_68 h68_69
private theorem h66_69 : Mixed 88397 88412 := mixed_join (b:=88398) h66_67 h67_69
private theorem h69_70 : Mixed 88412 88423 := g88411
private theorem h70_71 : Mixed 88423 88424 := r88423
private theorem h71_72 : Mixed 88424 88427 := g88423
private theorem h70_72 : Mixed 88423 88427 := mixed_join (b:=88424) h70_71 h71_72
private theorem h69_72 : Mixed 88412 88427 := mixed_join (b:=88423) h69_70 h70_72
private theorem h66_72 : Mixed 88397 88427 := mixed_join (b:=88412) h66_69 h69_72
private theorem h60_72 : Mixed 88337 88427 := mixed_join (b:=88397) h60_66 h66_72
private theorem h48_72 : Mixed 88259 88427 := mixed_join (b:=88337) h48_60 h60_72
private theorem h72_73 : Mixed 88427 88428 := r88427
private theorem h73_74 : Mixed 88428 88463 := g88427
private theorem h74_75 : Mixed 88463 88464 := r88463
private theorem h73_75 : Mixed 88428 88464 := mixed_join (b:=88463) h73_74 h74_75
private theorem h72_75 : Mixed 88427 88464 := mixed_join (b:=88428) h72_73 h73_75
private theorem h75_76 : Mixed 88464 88469 := g88463
private theorem h76_77 : Mixed 88469 88470 := r88469
private theorem h77_78 : Mixed 88470 88471 := g88469
private theorem h76_78 : Mixed 88469 88471 := mixed_join (b:=88470) h76_77 h77_78
private theorem h75_78 : Mixed 88464 88471 := mixed_join (b:=88469) h75_76 h76_78
private theorem h72_78 : Mixed 88427 88471 := mixed_join (b:=88464) h72_75 h75_78
private theorem h78_79 : Mixed 88471 88472 := r88471
private theorem h79_80 : Mixed 88472 88493 := g88471
private theorem h80_81 : Mixed 88493 88494 := r88493
private theorem h79_81 : Mixed 88472 88494 := mixed_join (b:=88493) h79_80 h80_81
private theorem h78_81 : Mixed 88471 88494 := mixed_join (b:=88472) h78_79 h79_81
private theorem h81_82 : Mixed 88494 88499 := g88493
private theorem h82_83 : Mixed 88499 88500 := r88499
private theorem h83_84 : Mixed 88500 88513 := g88499
private theorem h82_84 : Mixed 88499 88513 := mixed_join (b:=88500) h82_83 h83_84
private theorem h81_84 : Mixed 88494 88513 := mixed_join (b:=88499) h81_82 h82_84
private theorem h78_84 : Mixed 88471 88513 := mixed_join (b:=88494) h78_81 h81_84
private theorem h72_84 : Mixed 88427 88513 := mixed_join (b:=88471) h72_78 h78_84
private theorem h84_85 : Mixed 88513 88514 := r88513
private theorem h85_86 : Mixed 88514 88523 := g88513
private theorem h86_87 : Mixed 88523 88524 := r88523
private theorem h85_87 : Mixed 88514 88524 := mixed_join (b:=88523) h85_86 h86_87
private theorem h84_87 : Mixed 88513 88524 := mixed_join (b:=88514) h84_85 h85_87
private theorem h87_88 : Mixed 88524 88547 := g88523
private theorem h88_89 : Mixed 88547 88548 := r88547
private theorem h89_90 : Mixed 88548 88589 := g88547
private theorem h88_90 : Mixed 88547 88589 := mixed_join (b:=88548) h88_89 h89_90
private theorem h87_90 : Mixed 88524 88589 := mixed_join (b:=88547) h87_88 h88_90
private theorem h84_90 : Mixed 88513 88589 := mixed_join (b:=88524) h84_87 h87_90
private theorem h90_91 : Mixed 88589 88590 := r88589
private theorem h91_92 : Mixed 88590 88591 := g88589
private theorem h92_93 : Mixed 88591 88592 := r88591
private theorem h91_93 : Mixed 88590 88592 := mixed_join (b:=88591) h91_92 h92_93
private theorem h90_93 : Mixed 88589 88592 := mixed_join (b:=88590) h90_91 h91_93
private theorem h93_94 : Mixed 88592 88607 := g88591
private theorem h94_95 : Mixed 88607 88608 := r88607
private theorem h95_96 : Mixed 88608 88609 := g88607
private theorem h94_96 : Mixed 88607 88609 := mixed_join (b:=88608) h94_95 h95_96
private theorem h93_96 : Mixed 88592 88609 := mixed_join (b:=88607) h93_94 h94_96
private theorem h90_96 : Mixed 88589 88609 := mixed_join (b:=88592) h90_93 h93_96
private theorem h84_96 : Mixed 88513 88609 := mixed_join (b:=88589) h84_90 h90_96
private theorem h72_96 : Mixed 88427 88609 := mixed_join (b:=88513) h72_84 h84_96
private theorem h48_96 : Mixed 88259 88609 := mixed_join (b:=88427) h48_72 h72_96
private theorem h0_96 : Mixed 87917 88609 := mixed_join (b:=88259) h0_48 h48_96
public theorem rows : Mixed 87917 88609 := h0_96
end ButheNumeric.Rect.RectGroup180
