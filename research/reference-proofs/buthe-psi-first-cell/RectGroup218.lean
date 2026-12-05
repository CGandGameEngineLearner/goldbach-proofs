module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup218
private theorem s108917x0_1 : Sum (candidate 108917) 1 124 (-354) := checked (by decide +kernel)
private theorem p108917x0_1 : Sum (page 108917) 0 32 8487 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p108917x1_2 : Sum (page 108917) 32 32 (-6775) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p108917x2_3 : Sum (page 108917) 64 8 3107 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p108917x1_3 : Sum (page 108917) 32 40 (-3668) := join (a:=32) (n:=32) (m:=8) (z:=(-6775)) (w:=3107) p108917x1_2 p108917x2_3
private theorem p108917x0_3 : Sum (page 108917) 0 72 4819 := join (a:=0) (n:=32) (m:=40) (z:=8487) (w:=(-3668)) p108917x0_1 p108917x1_3
private theorem r108917 : Mixed 108917 108918 := rect_one (certify (K:=124) (blocks:=72) (s:=(-354)) (t:=4819) (by decide +kernel) s108917x0_1 p108917x0_3 (by decide +kernel))
private theorem g108917 : Mixed 108918 108923 := from_sparse (skip_interval (n:=5) (w:=0x2018202202) (by decide +kernel))
private theorem s108923x0_1 : Sum (candidate 108923) 1 126 (-282) := checked (by decide +kernel)
private theorem p108923x0_1 : Sum (page 108923) 0 32 8470 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p108923x1_2 : Sum (page 108923) 32 32 (-6763) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p108923x2_3 : Sum (page 108923) 64 7 3112 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p108923x1_3 : Sum (page 108923) 32 39 (-3651) := join (a:=32) (n:=32) (m:=7) (z:=(-6763)) (w:=3112) p108923x1_2 p108923x2_3
private theorem p108923x0_3 : Sum (page 108923) 0 71 4819 := join (a:=0) (n:=32) (m:=39) (z:=8470) (w:=(-3651)) p108923x0_1 p108923x1_3
private theorem r108923 : Mixed 108923 108924 := rect_one (certify (K:=126) (blocks:=71) (s:=(-282)) (t:=4819) (by decide +kernel) s108923x0_1 p108923x0_3 (by decide +kernel))
private theorem g108923 : Mixed 108924 108929 := from_sparse (skip_interval (n:=5) (w:=0x80048083204) (by decide +kernel))
private theorem s108929x0_1 : Sum (candidate 108929) 1 126 (-298) := checked (by decide +kernel)
private theorem p108929x0_1 : Sum (page 108929) 0 32 8473 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p108929x1_2 : Sum (page 108929) 32 32 (-6750) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p108929x2_3 : Sum (page 108929) 64 7 3112 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p108929x1_3 : Sum (page 108929) 32 39 (-3638) := join (a:=32) (n:=32) (m:=7) (z:=(-6750)) (w:=3112) p108929x1_2 p108929x2_3
private theorem p108929x0_3 : Sum (page 108929) 0 71 4835 := join (a:=0) (n:=32) (m:=39) (z:=8473) (w:=(-3638)) p108929x0_1 p108929x1_3
private theorem r108929 : Mixed 108929 108930 := rect_one (certify (K:=126) (blocks:=71) (s:=(-298)) (t:=4835) (by decide +kernel) s108929x0_1 p108929x0_3 (by decide +kernel))
private theorem g108929 : Mixed 108930 108943 := from_sparse (skip_interval (n:=13) (w:=0x2038100602148200a0201810c202) (by decide +kernel))
private theorem s108943x0_1 : Sum (candidate 108943) 1 126 (-261) := checked (by decide +kernel)
private theorem p108943x0_1 : Sum (page 108943) 0 32 8485 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p108943x1_2 : Sum (page 108943) 32 32 (-6781) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p108943x2_3 : Sum (page 108943) 64 7 3094 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p108943x1_3 : Sum (page 108943) 32 39 (-3687) := join (a:=32) (n:=32) (m:=7) (z:=(-6781)) (w:=3094) p108943x1_2 p108943x2_3
private theorem p108943x0_3 : Sum (page 108943) 0 71 4798 := join (a:=0) (n:=32) (m:=39) (z:=8485) (w:=(-3687)) p108943x0_1 p108943x1_3
private theorem r108943 : Mixed 108943 108944 := rect_one (certify (K:=126) (blocks:=71) (s:=(-261)) (t:=4798) (by decide +kernel) s108943x0_1 p108943x0_3 (by decide +kernel))
private theorem g108943 : Mixed 108944 108947 := from_sparse (skip_interval (n:=3) (w:=0x8a210) (by decide +kernel))
private theorem s108947x0_1 : Sum (candidate 108947) 1 126 (-276) := checked (by decide +kernel)
private theorem p108947x0_1 : Sum (page 108947) 0 32 8480 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p108947x1_2 : Sum (page 108947) 32 32 (-6770) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p108947x2_3 : Sum (page 108947) 64 7 3103 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p108947x1_3 : Sum (page 108947) 32 39 (-3667) := join (a:=32) (n:=32) (m:=7) (z:=(-6770)) (w:=3103) p108947x1_2 p108947x2_3
private theorem p108947x0_3 : Sum (page 108947) 0 71 4813 := join (a:=0) (n:=32) (m:=39) (z:=8480) (w:=(-3667)) p108947x0_1 p108947x1_3
private theorem r108947 : Mixed 108947 108948 := rect_one (certify (K:=126) (blocks:=71) (s:=(-276)) (t:=4813) (by decide +kernel) s108947x0_1 p108947x0_3 (by decide +kernel))
private theorem g108947 : Mixed 108948 108949 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s108949x0_1 : Sum (candidate 108949) 1 126 (-269) := checked (by decide +kernel)
private theorem p108949x0_1 : Sum (page 108949) 0 32 8477 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p108949x1_2 : Sum (page 108949) 32 32 (-6773) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p108949x2_3 : Sum (page 108949) 64 7 3102 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p108949x1_3 : Sum (page 108949) 32 39 (-3671) := join (a:=32) (n:=32) (m:=7) (z:=(-6773)) (w:=3102) p108949x1_2 p108949x2_3
private theorem p108949x0_3 : Sum (page 108949) 0 71 4806 := join (a:=0) (n:=32) (m:=39) (z:=8477) (w:=(-3671)) p108949x0_1 p108949x1_3
private theorem r108949 : Mixed 108949 108950 := rect_one (certify (K:=126) (blocks:=71) (s:=(-269)) (t:=4806) (by decide +kernel) s108949x0_1 p108949x0_3 (by decide +kernel))
private theorem g108949 : Mixed 108950 108959 := from_sparse (skip_interval (n:=9) (w:=0x2018100a02068200602) (by decide +kernel))
private theorem s108959x0_1 : Sum (candidate 108959) 1 126 (-269) := checked (by decide +kernel)
private theorem p108959x0_1 : Sum (page 108959) 0 32 8478 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p108959x1_2 : Sum (page 108959) 32 32 (-6779) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p108959x2_3 : Sum (page 108959) 64 7 3107 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p108959x1_3 : Sum (page 108959) 32 39 (-3672) := join (a:=32) (n:=32) (m:=7) (z:=(-6779)) (w:=3107) p108959x1_2 p108959x2_3
private theorem p108959x0_3 : Sum (page 108959) 0 71 4806 := join (a:=0) (n:=32) (m:=39) (z:=8478) (w:=(-3672)) p108959x0_1 p108959x1_3
private theorem r108959 : Mixed 108959 108960 := rect_one (certify (K:=126) (blocks:=71) (s:=(-269)) (t:=4806) (by decide +kernel) s108959x0_1 p108959x0_3 (by decide +kernel))
private theorem g108959 : Mixed 108960 108961 := from_sparse (skip_interval (n:=1) (w:=0x20) (by decide +kernel))
private theorem s108961x0_1 : Sum (candidate 108961) 1 126 (-276) := checked (by decide +kernel)
private theorem p108961x0_1 : Sum (page 108961) 0 32 8481 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p108961x1_2 : Sum (page 108961) 32 32 (-6778) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p108961x2_3 : Sum (page 108961) 64 7 3110 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p108961x1_3 : Sum (page 108961) 32 39 (-3668) := join (a:=32) (n:=32) (m:=7) (z:=(-6778)) (w:=3110) p108961x1_2 p108961x2_3
private theorem p108961x0_3 : Sum (page 108961) 0 71 4813 := join (a:=0) (n:=32) (m:=39) (z:=8481) (w:=(-3668)) p108961x0_1 p108961x1_3
private theorem r108961 : Mixed 108961 108962 := rect_one (certify (K:=126) (blocks:=71) (s:=(-276)) (t:=4813) (by decide +kernel) s108961x0_1 p108961x0_3 (by decide +kernel))
private theorem g108961 : Mixed 108962 108967 := from_sparse (skip_interval (n:=5) (w:=0x2028101202) (by decide +kernel))
private theorem s108967x0_1 : Sum (candidate 108967) 1 126 (-263) := checked (by decide +kernel)
private theorem p108967x0_1 : Sum (page 108967) 0 32 8473 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p108967x1_2 : Sum (page 108967) 32 32 (-6785) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p108967x2_3 : Sum (page 108967) 64 7 3112 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p108967x1_3 : Sum (page 108967) 32 39 (-3673) := join (a:=32) (n:=32) (m:=7) (z:=(-6785)) (w:=3112) p108967x1_2 p108967x2_3
private theorem p108967x0_3 : Sum (page 108967) 0 71 4800 := join (a:=0) (n:=32) (m:=39) (z:=8473) (w:=(-3673)) p108967x0_1 p108967x1_3
private theorem r108967 : Mixed 108967 108968 := rect_one (certify (K:=126) (blocks:=71) (s:=(-263)) (t:=4800) (by decide +kernel) s108967x0_1 p108967x0_3 (by decide +kernel))
private theorem g108967 : Mixed 108968 108971 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s108971x0_1 : Sum (candidate 108971) 1 126 (-253) := checked (by decide +kernel)
private theorem p108971x0_1 : Sum (page 108971) 0 32 8455 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p108971x1_2 : Sum (page 108971) 32 32 (-6776) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p108971x2_3 : Sum (page 108971) 64 7 3111 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p108971x1_3 : Sum (page 108971) 32 39 (-3665) := join (a:=32) (n:=32) (m:=7) (z:=(-6776)) (w:=3111) p108971x1_2 p108971x2_3
private theorem p108971x0_3 : Sum (page 108971) 0 71 4790 := join (a:=0) (n:=32) (m:=39) (z:=8455) (w:=(-3665)) p108971x0_1 p108971x1_3
private theorem r108971 : Mixed 108971 108972 := rect_one (certify (K:=126) (blocks:=71) (s:=(-253)) (t:=4790) (by decide +kernel) s108971x0_1 p108971x0_3 (by decide +kernel))
private theorem g108971 : Mixed 108972 108991 := from_sparse (skip_interval (n:=19) (w:=0x89204018080a08038081204068081610018087604) (by decide +kernel))
private theorem s108991x0_1 : Sum (candidate 108991) 1 126 (-245) := checked (by decide +kernel)
private theorem p108991x0_1 : Sum (page 108991) 0 32 8430 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p108991x1_2 : Sum (page 108991) 32 32 (-6769) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p108991x2_3 : Sum (page 108991) 64 7 3121 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p108991x1_3 : Sum (page 108991) 32 39 (-3648) := join (a:=32) (n:=32) (m:=7) (z:=(-6769)) (w:=3121) p108991x1_2 p108991x2_3
private theorem p108991x0_3 : Sum (page 108991) 0 71 4782 := join (a:=0) (n:=32) (m:=39) (z:=8430) (w:=(-3648)) p108991x0_1 p108991x1_3
private theorem r108991 : Mixed 108991 108992 := rect_one (certify (K:=126) (blocks:=71) (s:=(-245)) (t:=4782) (by decide +kernel) s108991x0_1 p108991x0_3 (by decide +kernel))
private theorem g108991 : Mixed 108992 109001 := from_sparse (skip_interval (n:=9) (w:=0x80d8080e04028080640) (by decide +kernel))
private theorem s109001x0_1 : Sum (candidate 109001) 1 126 (-217) := checked (by decide +kernel)
private theorem p109001x0_1 : Sum (page 109001) 0 32 8414 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109001x1_2 : Sum (page 109001) 32 32 (-6779) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109001x2_3 : Sum (page 109001) 64 7 3119 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109001x1_3 : Sum (page 109001) 32 39 (-3660) := join (a:=32) (n:=32) (m:=7) (z:=(-6779)) (w:=3119) p109001x1_2 p109001x2_3
private theorem p109001x0_3 : Sum (page 109001) 0 71 4754 := join (a:=0) (n:=32) (m:=39) (z:=8414) (w:=(-3660)) p109001x0_1 p109001x1_3
private theorem r109001 : Mixed 109001 109002 := rect_one (certify (K:=126) (blocks:=71) (s:=(-217)) (t:=4754) (by decide +kernel) s109001x0_1 p109001x0_3 (by decide +kernel))
private theorem g109001 : Mixed 109002 109013 := from_sparse (skip_interval (n:=11) (w:=0x100602218407a02018102602) (by decide +kernel))
private theorem s109013x0_1 : Sum (candidate 109013) 1 126 (-235) := checked (by decide +kernel)
private theorem p109013x0_1 : Sum (page 109013) 0 32 8405 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109013x1_2 : Sum (page 109013) 32 32 (-6743) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109013x2_3 : Sum (page 109013) 64 7 3110 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109013x1_3 : Sum (page 109013) 32 39 (-3633) := join (a:=32) (n:=32) (m:=7) (z:=(-6743)) (w:=3110) p109013x1_2 p109013x2_3
private theorem p109013x0_3 : Sum (page 109013) 0 71 4772 := join (a:=0) (n:=32) (m:=39) (z:=8405) (w:=(-3633)) p109013x0_1 p109013x1_3
private theorem r109013 : Mixed 109013 109014 := rect_one (certify (K:=126) (blocks:=71) (s:=(-235)) (t:=4772) (by decide +kernel) s109013x0_1 p109013x0_3 (by decide +kernel))
private theorem g109013 : Mixed 109014 109037 := from_sparse (skip_interval (n:=23) (w:=0x101202358201a02018103e020c88006023c8105202048200a02) (by decide +kernel))
private theorem s109037x0_1 : Sum (candidate 109037) 1 126 (-246) := checked (by decide +kernel)
private theorem p109037x0_1 : Sum (page 109037) 0 32 8410 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109037x1_2 : Sum (page 109037) 32 32 (-6742) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109037x2_3 : Sum (page 109037) 64 7 3115 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109037x1_3 : Sum (page 109037) 32 39 (-3627) := join (a:=32) (n:=32) (m:=7) (z:=(-6742)) (w:=3115) p109037x1_2 p109037x2_3
private theorem p109037x0_3 : Sum (page 109037) 0 71 4783 := join (a:=0) (n:=32) (m:=39) (z:=8410) (w:=(-3627)) p109037x0_1 p109037x1_3
private theorem r109037 : Mixed 109037 109038 := rect_one (certify (K:=126) (blocks:=71) (s:=(-246)) (t:=4783) (by decide +kernel) s109037x0_1 p109037x0_3 (by decide +kernel))
private theorem g109037 : Mixed 109038 109049 := from_sparse (skip_interval (n:=11) (w:=0x200602028101602018400e02) (by decide +kernel))
private theorem s109049x0_1 : Sum (candidate 109049) 1 126 (-258) := checked (by decide +kernel)
private theorem p109049x0_1 : Sum (page 109049) 0 32 8438 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109049x1_2 : Sum (page 109049) 32 32 (-6770) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109049x2_3 : Sum (page 109049) 64 7 3127 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109049x1_3 : Sum (page 109049) 32 39 (-3643) := join (a:=32) (n:=32) (m:=7) (z:=(-6770)) (w:=3127) p109049x1_2 p109049x2_3
private theorem p109049x0_3 : Sum (page 109049) 0 71 4795 := join (a:=0) (n:=32) (m:=39) (z:=8438) (w:=(-3643)) p109049x0_1 p109049x1_3
private theorem r109049 : Mixed 109049 109050 := rect_one (certify (K:=126) (blocks:=71) (s:=(-258)) (t:=4795) (by decide +kernel) s109049x0_1 p109049x0_3 (by decide +kernel))
private theorem g109049 : Mixed 109050 109063 := from_sparse (skip_interval (n:=13) (w:=0x25f810060206b540a020d8114e02) (by decide +kernel))
private theorem s109063x0_1 : Sum (candidate 109063) 1 126 (-222) := checked (by decide +kernel)
private theorem p109063x0_1 : Sum (page 109063) 0 32 8421 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109063x1_2 : Sum (page 109063) 32 32 (-6793) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109063x2_3 : Sum (page 109063) 64 7 3131 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109063x1_3 : Sum (page 109063) 32 39 (-3662) := join (a:=32) (n:=32) (m:=7) (z:=(-6793)) (w:=3131) p109063x1_2 p109063x2_3
private theorem p109063x0_3 : Sum (page 109063) 0 71 4759 := join (a:=0) (n:=32) (m:=39) (z:=8421) (w:=(-3662)) p109063x0_1 p109063x1_3
private theorem r109063 : Mixed 109063 109064 := rect_one (certify (K:=126) (blocks:=71) (s:=(-222)) (t:=4759) (by decide +kernel) s109063x0_1 p109063x0_3 (by decide +kernel))
private theorem g109063 : Mixed 109064 109073 := from_sparse (skip_interval (n:=9) (w:=0x10048083a04038080608) (by decide +kernel))
private theorem s109073x0_1 : Sum (candidate 109073) 1 126 (-209) := checked (by decide +kernel)
private theorem p109073x0_1 : Sum (page 109073) 0 32 8402 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109073x1_2 : Sum (page 109073) 32 32 (-6783) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109073x2_3 : Sum (page 109073) 64 7 3127 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109073x1_3 : Sum (page 109073) 32 39 (-3656) := join (a:=32) (n:=32) (m:=7) (z:=(-6783)) (w:=3127) p109073x1_2 p109073x2_3
private theorem p109073x0_3 : Sum (page 109073) 0 71 4746 := join (a:=0) (n:=32) (m:=39) (z:=8402) (w:=(-3656)) p109073x0_1 p109073x1_3
private theorem r109073 : Mixed 109073 109074 := rect_one (certify (K:=126) (blocks:=71) (s:=(-209)) (t:=4746) (by decide +kernel) s109073x0_1 p109073x0_3 (by decide +kernel))
private theorem g109073 : Mixed 109074 109097 := from_sparse (skip_interval (n:=23) (w:=0x2006023f8107602048801602028100602038202602018103202) (by decide +kernel))
private theorem s109097x0_1 : Sum (candidate 109097) 1 126 (-217) := checked (by decide +kernel)
private theorem p109097x0_1 : Sum (page 109097) 0 32 8411 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109097x1_2 : Sum (page 109097) 32 32 (-6774) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109097x2_3 : Sum (page 109097) 64 7 3117 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109097x1_3 : Sum (page 109097) 32 39 (-3657) := join (a:=32) (n:=32) (m:=7) (z:=(-6774)) (w:=3117) p109097x1_2 p109097x2_3
private theorem p109097x0_3 : Sum (page 109097) 0 71 4754 := join (a:=0) (n:=32) (m:=39) (z:=8411) (w:=(-3657)) p109097x0_1 p109097x1_3
private theorem r109097 : Mixed 109097 109098 := rect_one (certify (K:=126) (blocks:=71) (s:=(-217)) (t:=4754) (by decide +kernel) s109097x0_1 p109097x0_3 (by decide +kernel))
private theorem g109097 : Mixed 109098 109103 := from_sparse (skip_interval (n:=5) (w:=0x2018109e02) (by decide +kernel))
private theorem s109103x0_1 : Sum (candidate 109103) 1 126 (-212) := checked (by decide +kernel)
private theorem p109103x0_1 : Sum (page 109103) 0 32 8407 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109103x1_2 : Sum (page 109103) 32 32 (-6774) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109103x2_3 : Sum (page 109103) 64 7 3116 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109103x1_3 : Sum (page 109103) 32 39 (-3658) := join (a:=32) (n:=32) (m:=7) (z:=(-6774)) (w:=3116) p109103x1_2 p109103x2_3
private theorem p109103x0_3 : Sum (page 109103) 0 71 4749 := join (a:=0) (n:=32) (m:=39) (z:=8407) (w:=(-3658)) p109103x0_1 p109103x1_3
private theorem r109103 : Mixed 109103 109104 := rect_one (certify (K:=126) (blocks:=71) (s:=(-212)) (t:=4749) (by decide +kernel) s109103x0_1 p109103x0_3 (by decide +kernel))
private theorem g109103 : Mixed 109104 109111 := from_sparse (skip_interval (n:=7) (w:=0x80e04798080a10) (by decide +kernel))
private theorem s109111x0_1 : Sum (candidate 109111) 1 126 (-218) := checked (by decide +kernel)
private theorem p109111x0_1 : Sum (page 109111) 0 32 8403 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109111x1_2 : Sum (page 109111) 32 32 (-6765) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109111x2_3 : Sum (page 109111) 64 7 3117 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109111x1_3 : Sum (page 109111) 32 39 (-3648) := join (a:=32) (n:=32) (m:=7) (z:=(-6765)) (w:=3117) p109111x1_2 p109111x2_3
private theorem p109111x0_3 : Sum (page 109111) 0 71 4755 := join (a:=0) (n:=32) (m:=39) (z:=8403) (w:=(-3648)) p109111x0_1 p109111x1_3
private theorem r109111 : Mixed 109111 109112 := rect_one (certify (K:=126) (blocks:=71) (s:=(-218)) (t:=4755) (by decide +kernel) s109111x0_1 p109111x0_3 (by decide +kernel))
private theorem g109111 : Mixed 109112 109121 := from_sparse (skip_interval (n:=9) (w:=0x40018082604028080608) (by decide +kernel))
private theorem s109121x0_1 : Sum (candidate 109121) 1 126 (-229) := checked (by decide +kernel)
private theorem p109121x0_1 : Sum (page 109121) 0 32 8427 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109121x1_2 : Sum (page 109121) 32 32 (-6773) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109121x2_3 : Sum (page 109121) 64 7 3112 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109121x1_3 : Sum (page 109121) 32 39 (-3661) := join (a:=32) (n:=32) (m:=7) (z:=(-6773)) (w:=3112) p109121x1_2 p109121x2_3
private theorem p109121x0_3 : Sum (page 109121) 0 71 4766 := join (a:=0) (n:=32) (m:=39) (z:=8427) (w:=(-3661)) p109121x0_1 p109121x1_3
private theorem r109121 : Mixed 109121 109122 := rect_one (certify (K:=126) (blocks:=71) (s:=(-229)) (t:=4766) (by decide +kernel) s109121x0_1 p109121x0_3 (by decide +kernel))
private theorem g109121 : Mixed 109122 109133 := from_sparse (skip_interval (n:=11) (w:=0x1006021e8203a02048106202) (by decide +kernel))
private theorem s109133x0_1 : Sum (candidate 109133) 1 126 (-240) := checked (by decide +kernel)
private theorem p109133x0_1 : Sum (page 109133) 0 32 8475 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109133x1_2 : Sum (page 109133) 32 32 (-6820) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109133x2_3 : Sum (page 109133) 64 7 3122 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109133x1_3 : Sum (page 109133) 32 39 (-3698) := join (a:=32) (n:=32) (m:=7) (z:=(-6820)) (w:=3122) p109133x1_2 p109133x2_3
private theorem p109133x0_3 : Sum (page 109133) 0 71 4777 := join (a:=0) (n:=32) (m:=39) (z:=8475) (w:=(-3698)) p109133x0_1 p109133x1_3
private theorem r109133 : Mixed 109133 109134 := rect_one (certify (K:=126) (blocks:=71) (s:=(-240)) (t:=4777) (by decide +kernel) s109133x0_1 p109133x0_3 (by decide +kernel))
private theorem g109133 : Mixed 109134 109139 := from_sparse (skip_interval (n:=5) (w:=0x2018400a02) (by decide +kernel))
private theorem s109139x0_1 : Sum (candidate 109139) 1 126 (-254) := checked (by decide +kernel)
private theorem p109139x0_1 : Sum (page 109139) 0 32 8485 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109139x1_2 : Sum (page 109139) 32 32 (-6811) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109139x2_3 : Sum (page 109139) 64 7 3117 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109139x1_3 : Sum (page 109139) 32 39 (-3694) := join (a:=32) (n:=32) (m:=7) (z:=(-6811)) (w:=3117) p109139x1_2 p109139x2_3
private theorem p109139x0_3 : Sum (page 109139) 0 71 4791 := join (a:=0) (n:=32) (m:=39) (z:=8485) (w:=(-3694)) p109139x0_1 p109139x1_3
private theorem r109139 : Mixed 109139 109140 := rect_one (certify (K:=126) (blocks:=71) (s:=(-254)) (t:=4791) (by decide +kernel) s109139x0_1 p109139x0_3 (by decide +kernel))
private theorem g109139 : Mixed 109140 109141 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s109141x0_1 : Sum (candidate 109141) 1 126 (-253) := checked (by decide +kernel)
private theorem p109141x0_1 : Sum (page 109141) 0 32 8481 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109141x1_2 : Sum (page 109141) 32 32 (-6807) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109141x2_3 : Sum (page 109141) 64 7 3116 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109141x1_3 : Sum (page 109141) 32 39 (-3691) := join (a:=32) (n:=32) (m:=7) (z:=(-6807)) (w:=3116) p109141x1_2 p109141x2_3
private theorem p109141x0_3 : Sum (page 109141) 0 71 4790 := join (a:=0) (n:=32) (m:=39) (z:=8481) (w:=(-3691)) p109141x0_1 p109141x1_3
private theorem r109141 : Mixed 109141 109142 := rect_one (certify (K:=126) (blocks:=71) (s:=(-253)) (t:=4790) (by decide +kernel) s109141x0_1 p109141x0_3 (by decide +kernel))
private theorem g109141 : Mixed 109142 109147 := from_sparse (skip_interval (n:=5) (w:=0x2028201202) (by decide +kernel))
private theorem s109147x0_1 : Sum (candidate 109147) 1 126 (-246) := checked (by decide +kernel)
private theorem p109147x0_1 : Sum (page 109147) 0 32 8495 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109147x1_2 : Sum (page 109147) 32 32 (-6835) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109147x2_3 : Sum (page 109147) 64 7 3123 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109147x1_3 : Sum (page 109147) 32 39 (-3712) := join (a:=32) (n:=32) (m:=7) (z:=(-6835)) (w:=3123) p109147x1_2 p109147x2_3
private theorem p109147x0_3 : Sum (page 109147) 0 71 4783 := join (a:=0) (n:=32) (m:=39) (z:=8495) (w:=(-3712)) p109147x0_1 p109147x1_3
private theorem r109147 : Mixed 109147 109148 := rect_one (certify (K:=126) (blocks:=71) (s:=(-246)) (t:=4783) (by decide +kernel) s109147x0_1 p109147x0_3 (by decide +kernel))
private theorem g109147 : Mixed 109148 109159 := from_sparse (skip_interval (n:=11) (w:=0x82204018081620038080604) (by decide +kernel))
private theorem s109159x0_1 : Sum (candidate 109159) 1 126 (-212) := checked (by decide +kernel)
private theorem p109159x0_1 : Sum (page 109159) 0 32 8470 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109159x1_2 : Sum (page 109159) 32 32 (-6839) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109159x2_3 : Sum (page 109159) 64 7 3118 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109159x1_3 : Sum (page 109159) 32 39 (-3721) := join (a:=32) (n:=32) (m:=7) (z:=(-6839)) (w:=3118) p109159x1_2 p109159x2_3
private theorem p109159x0_3 : Sum (page 109159) 0 71 4749 := join (a:=0) (n:=32) (m:=39) (z:=8470) (w:=(-3721)) p109159x0_1 p109159x1_3
private theorem r109159 : Mixed 109159 109160 := rect_one (certify (K:=126) (blocks:=71) (s:=(-212)) (t:=4749) (by decide +kernel) s109159x0_1 p109159x0_3 (by decide +kernel))
private theorem g109159 : Mixed 109160 109169 := from_sparse (skip_interval (n:=9) (w:=0x10018080a04568083608) (by decide +kernel))
private theorem s109169x0_1 : Sum (candidate 109169) 1 125 (-229) := checked (by decide +kernel)
private theorem p109169x0_1 : Sum (page 109169) 0 32 8455 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109169x1_2 : Sum (page 109169) 32 32 (-6841) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109169x2_3 : Sum (page 109169) 64 7 3116 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109169x1_3 : Sum (page 109169) 32 39 (-3725) := join (a:=32) (n:=32) (m:=7) (z:=(-6841)) (w:=3116) p109169x1_2 p109169x2_3
private theorem p109169x0_3 : Sum (page 109169) 0 71 4730 := join (a:=0) (n:=32) (m:=39) (z:=8455) (w:=(-3725)) p109169x0_1 p109169x1_3
private theorem r109169 : Mixed 109169 109170 := rect_one (certify (K:=125) (blocks:=71) (s:=(-229)) (t:=4730) (by decide +kernel) s109169x0_1 p109169x0_3 (by decide +kernel))
private theorem g109169 : Mixed 109170 109171 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s109171x0_1 : Sum (candidate 109171) 1 125 (-237) := checked (by decide +kernel)
private theorem p109171x0_1 : Sum (page 109171) 0 32 8464 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109171x1_2 : Sum (page 109171) 32 32 (-6845) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109171x2_3 : Sum (page 109171) 64 7 3119 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109171x1_3 : Sum (page 109171) 32 39 (-3726) := join (a:=32) (n:=32) (m:=7) (z:=(-6845)) (w:=3119) p109171x1_2 p109171x2_3
private theorem p109171x0_3 : Sum (page 109171) 0 71 4738 := join (a:=0) (n:=32) (m:=39) (z:=8464) (w:=(-3726)) p109171x0_1 p109171x1_3
private theorem r109171 : Mixed 109171 109172 := rect_one (certify (K:=125) (blocks:=71) (s:=(-237)) (t:=4738) (by decide +kernel) s109171x0_1 p109171x0_3 (by decide +kernel))
private theorem g109171 : Mixed 109172 109199 := from_sparse (skip_interval (n:=27) (w:=0x81204028080e08018091204068080680148082e040480856080c8080604) (by decide +kernel))
private theorem s109199x0_1 : Sum (candidate 109199) 1 125 (-210) := checked (by decide +kernel)
private theorem p109199x0_1 : Sum (page 109199) 0 32 8400 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109199x1_2 : Sum (page 109199) 32 32 (-6803) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109199x2_3 : Sum (page 109199) 64 7 3114 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109199x1_3 : Sum (page 109199) 32 39 (-3689) := join (a:=32) (n:=32) (m:=7) (z:=(-6803)) (w:=3114) p109199x1_2 p109199x2_3
private theorem p109199x0_3 : Sum (page 109199) 0 71 4711 := join (a:=0) (n:=32) (m:=39) (z:=8400) (w:=(-3689)) p109199x0_1 p109199x1_3
private theorem r109199 : Mixed 109199 109200 := rect_one (certify (K:=125) (blocks:=71) (s:=(-210)) (t:=4711) (by decide +kernel) s109199x0_1 p109199x0_3 (by decide +kernel))
private theorem g109199 : Mixed 109200 109201 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s109201x0_1 : Sum (candidate 109201) 1 125 (-207) := checked (by decide +kernel)
private theorem p109201x0_1 : Sum (page 109201) 0 32 8404 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109201x1_2 : Sum (page 109201) 32 32 (-6812) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109201x2_3 : Sum (page 109201) 64 7 3116 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109201x1_3 : Sum (page 109201) 32 39 (-3696) := join (a:=32) (n:=32) (m:=7) (z:=(-6812)) (w:=3116) p109201x1_2 p109201x2_3
private theorem p109201x0_3 : Sum (page 109201) 0 71 4708 := join (a:=0) (n:=32) (m:=39) (z:=8404) (w:=(-3696)) p109201x0_1 p109201x1_3
private theorem r109201 : Mixed 109201 109202 := rect_one (certify (K:=125) (blocks:=71) (s:=(-207)) (t:=4708) (by decide +kernel) s109201x0_1 p109201x0_3 (by decide +kernel))
private theorem g109201 : Mixed 109202 109211 := from_sparse (skip_interval (n:=9) (w:=0x2018200e02028100602) (by decide +kernel))
private theorem s109211x0_1 : Sum (candidate 109211) 1 125 (-247) := checked (by decide +kernel)
private theorem p109211x0_1 : Sum (page 109211) 0 32 8420 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109211x1_2 : Sum (page 109211) 32 32 (-6794) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109211x2_3 : Sum (page 109211) 64 7 3122 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109211x1_3 : Sum (page 109211) 32 39 (-3672) := join (a:=32) (n:=32) (m:=7) (z:=(-6794)) (w:=3122) p109211x1_2 p109211x2_3
private theorem p109211x0_3 : Sum (page 109211) 0 71 4748 := join (a:=0) (n:=32) (m:=39) (z:=8420) (w:=(-3672)) p109211x0_1 p109211x1_3
private theorem r109211 : Mixed 109211 109212 := rect_one (certify (K:=125) (blocks:=71) (s:=(-247)) (t:=4748) (by decide +kernel) s109211x0_1 p109211x0_3 (by decide +kernel))
private theorem g109211 : Mixed 109212 109229 := from_sparse (skip_interval (n:=17) (w:=0x4018083208778080604058092a200d8081a04) (by decide +kernel))
private theorem s109229x0_1 : Sum (candidate 109229) 1 125 (-215) := checked (by decide +kernel)
private theorem p109229x0_1 : Sum (page 109229) 0 32 8396 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109229x1_2 : Sum (page 109229) 32 32 (-6801) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109229x2_3 : Sum (page 109229) 64 7 3121 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109229x1_3 : Sum (page 109229) 32 39 (-3680) := join (a:=32) (n:=32) (m:=7) (z:=(-6801)) (w:=3121) p109229x1_2 p109229x2_3
private theorem p109229x0_3 : Sum (page 109229) 0 71 4716 := join (a:=0) (n:=32) (m:=39) (z:=8396) (w:=(-3680)) p109229x0_1 p109229x1_3
private theorem r109229 : Mixed 109229 109230 := rect_one (certify (K:=125) (blocks:=71) (s:=(-215)) (t:=4716) (by decide +kernel) s109229x0_1 p109229x0_3 (by decide +kernel))
private theorem g109229 : Mixed 109230 109253 := from_sparse (skip_interval (n:=23) (w:=0x10120203900d602018103a020582006029c8100a02048402602) (by decide +kernel))
private theorem s109253x0_1 : Sum (candidate 109253) 1 125 (-211) := checked (by decide +kernel)
private theorem p109253x0_1 : Sum (page 109253) 0 32 8436 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109253x1_2 : Sum (page 109253) 32 32 (-6834) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109253x2_3 : Sum (page 109253) 64 7 3110 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109253x1_3 : Sum (page 109253) 32 39 (-3724) := join (a:=32) (n:=32) (m:=7) (z:=(-6834)) (w:=3110) p109253x1_2 p109253x2_3
private theorem p109253x0_3 : Sum (page 109253) 0 71 4712 := join (a:=0) (n:=32) (m:=39) (z:=8436) (w:=(-3724)) p109253x0_1 p109253x1_3
private theorem r109253 : Mixed 109253 109254 := rect_one (certify (K:=125) (blocks:=71) (s:=(-211)) (t:=4712) (by decide +kernel) s109253x0_1 p109253x0_3 (by decide +kernel))
private theorem g109253 : Mixed 109254 109267 := from_sparse (skip_interval (n:=13) (w:=0x2028400602128102202018200a02) (by decide +kernel))
private theorem s109267x0_1 : Sum (candidate 109267) 1 125 (-183) := checked (by decide +kernel)
private theorem p109267x0_1 : Sum (page 109267) 0 32 8410 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109267x1_2 : Sum (page 109267) 32 32 (-6844) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109267x2_3 : Sum (page 109267) 64 7 3118 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109267x1_3 : Sum (page 109267) 32 39 (-3726) := join (a:=32) (n:=32) (m:=7) (z:=(-6844)) (w:=3118) p109267x1_2 p109267x2_3
private theorem p109267x0_3 : Sum (page 109267) 0 71 4684 := join (a:=0) (n:=32) (m:=39) (z:=8410) (w:=(-3726)) p109267x0_1 p109267x1_3
private theorem r109267 : Mixed 109267 109268 := rect_one (certify (K:=125) (blocks:=71) (s:=(-183)) (t:=4684) (by decide +kernel) s109267x0_1 p109267x0_3 (by decide +kernel))
private theorem g109267 : Mixed 109268 109279 := from_sparse (skip_interval (n:=11) (w:=0x80e04018082e0838808a204) (by decide +kernel))
private theorem s109279x0_1 : Sum (candidate 109279) 1 125 (-176) := checked (by decide +kernel)
private theorem p109279x0_1 : Sum (page 109279) 0 32 8398 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109279x1_2 : Sum (page 109279) 32 32 (-6842) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109279x2_3 : Sum (page 109279) 64 7 3121 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109279x1_3 : Sum (page 109279) 32 39 (-3721) := join (a:=32) (n:=32) (m:=7) (z:=(-6842)) (w:=3121) p109279x1_2 p109279x2_3
private theorem p109279x0_3 : Sum (page 109279) 0 71 4677 := join (a:=0) (n:=32) (m:=39) (z:=8398) (w:=(-3721)) p109279x0_1 p109279x1_3
private theorem r109279 : Mixed 109279 109280 := rect_one (certify (K:=125) (blocks:=71) (s:=(-176)) (t:=4677) (by decide +kernel) s109279x0_1 p109279x0_3 (by decide +kernel))
private theorem g109279 : Mixed 109280 109297 := from_sparse (skip_interval (n:=17) (w:=0x100280806040380a4a08048080a04338080620) (by decide +kernel))
private theorem s109297x0_1 : Sum (candidate 109297) 1 125 (-190) := checked (by decide +kernel)
private theorem p109297x0_1 : Sum (page 109297) 0 32 8373 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109297x1_2 : Sum (page 109297) 32 32 (-6809) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109297x2_3 : Sum (page 109297) 64 7 3127 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109297x1_3 : Sum (page 109297) 32 39 (-3682) := join (a:=32) (n:=32) (m:=7) (z:=(-6809)) (w:=3127) p109297x1_2 p109297x2_3
private theorem p109297x0_3 : Sum (page 109297) 0 71 4691 := join (a:=0) (n:=32) (m:=39) (z:=8373) (w:=(-3682)) p109297x0_1 p109297x1_3
private theorem r109297 : Mixed 109297 109298 := rect_one (certify (K:=125) (blocks:=71) (s:=(-190)) (t:=4691) (by decide +kernel) s109297x0_1 p109297x0_3 (by decide +kernel))
private theorem g109297 : Mixed 109298 109303 := from_sparse (skip_interval (n:=5) (w:=0x20e8100602) (by decide +kernel))
private theorem s109303x0_1 : Sum (candidate 109303) 1 125 (-227) := checked (by decide +kernel)
private theorem p109303x0_1 : Sum (page 109303) 0 32 8373 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109303x1_2 : Sum (page 109303) 32 32 (-6769) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109303x2_3 : Sum (page 109303) 64 7 3124 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109303x1_3 : Sum (page 109303) 32 39 (-3645) := join (a:=32) (n:=32) (m:=7) (z:=(-6769)) (w:=3124) p109303x1_2 p109303x2_3
private theorem p109303x0_3 : Sum (page 109303) 0 71 4728 := join (a:=0) (n:=32) (m:=39) (z:=8373) (w:=(-3645)) p109303x0_1 p109303x1_3
private theorem r109303 : Mixed 109303 109304 := rect_one (certify (K:=125) (blocks:=71) (s:=(-227)) (t:=4728) (by decide +kernel) s109303x0_1 p109303x0_3 (by decide +kernel))
private theorem g109303 : Mixed 109304 109313 := from_sparse (skip_interval (n:=9) (w:=0x1000180a3204058081208) (by decide +kernel))
private theorem s109313x0_1 : Sum (candidate 109313) 1 125 (-259) := checked (by decide +kernel)
private theorem p109313x0_1 : Sum (page 109313) 0 32 8395 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109313x1_2 : Sum (page 109313) 32 32 (-6759) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109313x2_3 : Sum (page 109313) 64 7 3124 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109313x1_3 : Sum (page 109313) 32 39 (-3635) := join (a:=32) (n:=32) (m:=7) (z:=(-6759)) (w:=3124) p109313x1_2 p109313x2_3
private theorem p109313x0_3 : Sum (page 109313) 0 71 4760 := join (a:=0) (n:=32) (m:=39) (z:=8395) (w:=(-3635)) p109313x0_1 p109313x1_3
private theorem r109313 : Mixed 109313 109314 := rect_one (certify (K:=125) (blocks:=71) (s:=(-259)) (t:=4760) (by decide +kernel) s109313x0_1 p109313x0_3 (by decide +kernel))
private theorem g109313 : Mixed 109314 109321 := from_sparse (skip_interval (n:=7) (w:=0x206202018100a02) (by decide +kernel))
private theorem s109321x0_1 : Sum (candidate 109321) 1 125 (-253) := checked (by decide +kernel)
private theorem p109321x0_1 : Sum (page 109321) 0 32 8389 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109321x1_2 : Sum (page 109321) 32 32 (-6759) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109321x2_3 : Sum (page 109321) 64 7 3124 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109321x1_3 : Sum (page 109321) 32 39 (-3635) := join (a:=32) (n:=32) (m:=7) (z:=(-6759)) (w:=3124) p109321x1_2 p109321x2_3
private theorem p109321x0_3 : Sum (page 109321) 0 71 4754 := join (a:=0) (n:=32) (m:=39) (z:=8389) (w:=(-3635)) p109321x0_1 p109321x1_3
private theorem r109321 : Mixed 109321 109322 := rect_one (certify (K:=125) (blocks:=71) (s:=(-253)) (t:=4754) (by decide +kernel) s109321x0_1 p109321x0_3 (by decide +kernel))
private theorem g109321 : Mixed 109322 109331 := from_sparse (skip_interval (n:=9) (w:=0x20184022020c8103602) (by decide +kernel))
private theorem s109331x0_1 : Sum (candidate 109331) 1 125 (-269) := checked (by decide +kernel)
private theorem p109331x0_1 : Sum (page 109331) 0 32 8399 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109331x1_2 : Sum (page 109331) 32 32 (-6742) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109331x2_3 : Sum (page 109331) 64 7 3113 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109331x1_3 : Sum (page 109331) 32 39 (-3629) := join (a:=32) (n:=32) (m:=7) (z:=(-6742)) (w:=3113) p109331x1_2 p109331x2_3
private theorem p109331x0_3 : Sum (page 109331) 0 71 4770 := join (a:=0) (n:=32) (m:=39) (z:=8399) (w:=(-3629)) p109331x0_1 p109331x1_3
private theorem r109331 : Mixed 109331 109332 := rect_one (certify (K:=125) (blocks:=71) (s:=(-269)) (t:=4770) (by decide +kernel) s109331x0_1 p109331x0_3 (by decide +kernel))
private theorem g109331 : Mixed 109332 109357 := from_sparse (skip_interval (n:=25) (w:=0x4028080608058085604018080a205480812041a8083e08018080e04) (by decide +kernel))
private theorem s109357x0_1 : Sum (candidate 109357) 1 125 (-256) := checked (by decide +kernel)
private theorem p109357x0_1 : Sum (page 109357) 0 32 8427 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109357x1_2 : Sum (page 109357) 32 32 (-6765) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109357x2_3 : Sum (page 109357) 64 7 3095 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109357x1_3 : Sum (page 109357) 32 39 (-3670) := join (a:=32) (n:=32) (m:=7) (z:=(-6765)) (w:=3095) p109357x1_2 p109357x2_3
private theorem p109357x0_3 : Sum (page 109357) 0 71 4757 := join (a:=0) (n:=32) (m:=39) (z:=8427) (w:=(-3670)) p109357x0_1 p109357x1_3
private theorem r109357 : Mixed 109357 109358 := rect_one (certify (K:=125) (blocks:=71) (s:=(-256)) (t:=4757) (by decide +kernel) s109357x0_1 p109357x0_3 (by decide +kernel))
private theorem g109357 : Mixed 109358 109363 := from_sparse (skip_interval (n:=5) (w:=0x2038401202) (by decide +kernel))
private theorem s109363x0_1 : Sum (candidate 109363) 1 125 (-238) := checked (by decide +kernel)
private theorem p109363x0_1 : Sum (page 109363) 0 32 8397 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109363x1_2 : Sum (page 109363) 32 32 (-6755) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109363x2_3 : Sum (page 109363) 64 7 3097 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109363x1_3 : Sum (page 109363) 32 39 (-3658) := join (a:=32) (n:=32) (m:=7) (z:=(-6755)) (w:=3097) p109363x1_2 p109363x2_3
private theorem p109363x0_3 : Sum (page 109363) 0 71 4739 := join (a:=0) (n:=32) (m:=39) (z:=8397) (w:=(-3658)) p109363x0_1 p109363x1_3
private theorem r109363 : Mixed 109363 109364 := rect_one (certify (K:=125) (blocks:=71) (s:=(-238)) (t:=4739) (by decide +kernel) s109363x0_1 p109363x0_3 (by decide +kernel))
private theorem g109363 : Mixed 109364 109367 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s109367x0_1 : Sum (candidate 109367) 1 125 (-208) := checked (by decide +kernel)
private theorem p109367x0_1 : Sum (page 109367) 0 32 8381 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109367x1_2 : Sum (page 109367) 32 32 (-6762) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109367x2_3 : Sum (page 109367) 64 7 3090 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109367x1_3 : Sum (page 109367) 32 39 (-3672) := join (a:=32) (n:=32) (m:=7) (z:=(-6762)) (w:=3090) p109367x1_2 p109367x2_3
private theorem p109367x0_3 : Sum (page 109367) 0 71 4709 := join (a:=0) (n:=32) (m:=39) (z:=8381) (w:=(-3672)) p109367x0_1 p109367x1_3
private theorem r109367 : Mixed 109367 109368 := rect_one (certify (K:=125) (blocks:=71) (s:=(-208)) (t:=4709) (by decide +kernel) s109367x0_1 p109367x0_3 (by decide +kernel))
private theorem g109367 : Mixed 109368 109379 := from_sparse (skip_interval (n:=11) (w:=0x83640038081604018081a08) (by decide +kernel))
private theorem s109379x0_1 : Sum (candidate 109379) 1 125 (-216) := checked (by decide +kernel)
private theorem p109379x0_1 : Sum (page 109379) 0 32 8407 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109379x1_2 : Sum (page 109379) 32 32 (-6778) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109379x2_3 : Sum (page 109379) 64 7 3088 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109379x1_3 : Sum (page 109379) 32 39 (-3690) := join (a:=32) (n:=32) (m:=7) (z:=(-6778)) (w:=3088) p109379x1_2 p109379x2_3
private theorem p109379x0_3 : Sum (page 109379) 0 71 4717 := join (a:=0) (n:=32) (m:=39) (z:=8407) (w:=(-3690)) p109379x0_1 p109379x1_3
private theorem r109379 : Mixed 109379 109380 := rect_one (certify (K:=125) (blocks:=71) (s:=(-216)) (t:=4717) (by decide +kernel) s109379x0_1 p109379x0_3 (by decide +kernel))
private theorem g109379 : Mixed 109380 109387 := from_sparse (skip_interval (n:=7) (w:=0x80a0801808b204) (by decide +kernel))
private theorem s109387x0_1 : Sum (candidate 109387) 1 125 (-222) := checked (by decide +kernel)
private theorem p109387x0_1 : Sum (page 109387) 0 32 8425 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109387x1_2 : Sum (page 109387) 32 32 (-6788) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109387x2_3 : Sum (page 109387) 64 7 3086 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109387x1_3 : Sum (page 109387) 32 39 (-3702) := join (a:=32) (n:=32) (m:=7) (z:=(-6788)) (w:=3086) p109387x1_2 p109387x2_3
private theorem p109387x0_3 : Sum (page 109387) 0 71 4723 := join (a:=0) (n:=32) (m:=39) (z:=8425) (w:=(-3702)) p109387x0_1 p109387x1_3
private theorem r109387 : Mixed 109387 109388 := rect_one (certify (K:=125) (blocks:=71) (s:=(-222)) (t:=4723) (by decide +kernel) s109387x0_1 p109387x0_3 (by decide +kernel))
private theorem g109387 : Mixed 109388 109391 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s109391x0_1 : Sum (candidate 109391) 1 125 (-206) := checked (by decide +kernel)
private theorem p109391x0_1 : Sum (page 109391) 0 32 8409 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109391x1_2 : Sum (page 109391) 32 32 (-6788) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109391x2_3 : Sum (page 109391) 64 7 3086 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109391x1_3 : Sum (page 109391) 32 39 (-3702) := join (a:=32) (n:=32) (m:=7) (z:=(-6788)) (w:=3086) p109391x1_2 p109391x2_3
private theorem p109391x0_3 : Sum (page 109391) 0 71 4707 := join (a:=0) (n:=32) (m:=39) (z:=8409) (w:=(-3702)) p109391x0_1 p109391x1_3
private theorem r109391 : Mixed 109391 109392 := rect_one (certify (K:=125) (blocks:=71) (s:=(-206)) (t:=4707) (by decide +kernel) s109391x0_1 p109391x0_3 (by decide +kernel))
private theorem g109391 : Mixed 109392 109397 := from_sparse (skip_interval (n:=5) (w:=0x4048091610) (by decide +kernel))
private theorem s109397x0_1 : Sum (candidate 109397) 1 125 (-238) := checked (by decide +kernel)
private theorem p109397x0_1 : Sum (page 109397) 0 32 8416 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109397x1_2 : Sum (page 109397) 32 32 (-6764) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109397x2_3 : Sum (page 109397) 64 7 3087 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109397x1_3 : Sum (page 109397) 32 39 (-3677) := join (a:=32) (n:=32) (m:=7) (z:=(-6764)) (w:=3087) p109397x1_2 p109397x2_3
private theorem p109397x0_3 : Sum (page 109397) 0 71 4739 := join (a:=0) (n:=32) (m:=39) (z:=8416) (w:=(-3677)) p109397x0_1 p109397x1_3
private theorem r109397 : Mixed 109397 109398 := rect_one (certify (K:=125) (blocks:=71) (s:=(-238)) (t:=4739) (by decide +kernel) s109397x0_1 p109397x0_3 (by decide +kernel))
private theorem g109397 : Mixed 109398 109423 := from_sparse (skip_interval (n:=25) (w:=0x20681006029f8200a02048102e02128800602028100e02018203e02) (by decide +kernel))
private theorem s109423x0_1 : Sum (candidate 109423) 1 125 (-240) := checked (by decide +kernel)
private theorem p109423x0_1 : Sum (page 109423) 0 32 8418 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109423x1_2 : Sum (page 109423) 32 32 (-6776) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109423x2_3 : Sum (page 109423) 64 7 3099 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109423x1_3 : Sum (page 109423) 32 39 (-3677) := join (a:=32) (n:=32) (m:=7) (z:=(-6776)) (w:=3099) p109423x1_2 p109423x2_3
private theorem p109423x0_3 : Sum (page 109423) 0 71 4741 := join (a:=0) (n:=32) (m:=39) (z:=8418) (w:=(-3677)) p109423x0_1 p109423x1_3
private theorem r109423 : Mixed 109423 109424 := rect_one (certify (K:=125) (blocks:=71) (s:=(-240)) (t:=4741) (by decide +kernel) s109423x0_1 p109423x0_3 (by decide +kernel))
private theorem g109423 : Mixed 109424 109433 := from_sparse (skip_interval (n:=9) (w:=0x8288082204248080610) (by decide +kernel))
private theorem h0_1 : Mixed 108917 108918 := r108917
private theorem h1_2 : Mixed 108918 108923 := g108917
private theorem h2_3 : Mixed 108923 108924 := r108923
private theorem h1_3 : Mixed 108918 108924 := mixed_join (b:=108923) h1_2 h2_3
private theorem h0_3 : Mixed 108917 108924 := mixed_join (b:=108918) h0_1 h1_3
private theorem h3_4 : Mixed 108924 108929 := g108923
private theorem h4_5 : Mixed 108929 108930 := r108929
private theorem h5_6 : Mixed 108930 108943 := g108929
private theorem h4_6 : Mixed 108929 108943 := mixed_join (b:=108930) h4_5 h5_6
private theorem h3_6 : Mixed 108924 108943 := mixed_join (b:=108929) h3_4 h4_6
private theorem h0_6 : Mixed 108917 108943 := mixed_join (b:=108924) h0_3 h3_6
private theorem h6_7 : Mixed 108943 108944 := r108943
private theorem h7_8 : Mixed 108944 108947 := g108943
private theorem h8_9 : Mixed 108947 108948 := r108947
private theorem h7_9 : Mixed 108944 108948 := mixed_join (b:=108947) h7_8 h8_9
private theorem h6_9 : Mixed 108943 108948 := mixed_join (b:=108944) h6_7 h7_9
private theorem h9_10 : Mixed 108948 108949 := g108947
private theorem h10_11 : Mixed 108949 108950 := r108949
private theorem h11_12 : Mixed 108950 108959 := g108949
private theorem h10_12 : Mixed 108949 108959 := mixed_join (b:=108950) h10_11 h11_12
private theorem h9_12 : Mixed 108948 108959 := mixed_join (b:=108949) h9_10 h10_12
private theorem h6_12 : Mixed 108943 108959 := mixed_join (b:=108948) h6_9 h9_12
private theorem h0_12 : Mixed 108917 108959 := mixed_join (b:=108943) h0_6 h6_12
private theorem h12_13 : Mixed 108959 108960 := r108959
private theorem h13_14 : Mixed 108960 108961 := g108959
private theorem h14_15 : Mixed 108961 108962 := r108961
private theorem h13_15 : Mixed 108960 108962 := mixed_join (b:=108961) h13_14 h14_15
private theorem h12_15 : Mixed 108959 108962 := mixed_join (b:=108960) h12_13 h13_15
private theorem h15_16 : Mixed 108962 108967 := g108961
private theorem h16_17 : Mixed 108967 108968 := r108967
private theorem h17_18 : Mixed 108968 108971 := g108967
private theorem h16_18 : Mixed 108967 108971 := mixed_join (b:=108968) h16_17 h17_18
private theorem h15_18 : Mixed 108962 108971 := mixed_join (b:=108967) h15_16 h16_18
private theorem h12_18 : Mixed 108959 108971 := mixed_join (b:=108962) h12_15 h15_18
private theorem h18_19 : Mixed 108971 108972 := r108971
private theorem h19_20 : Mixed 108972 108991 := g108971
private theorem h20_21 : Mixed 108991 108992 := r108991
private theorem h19_21 : Mixed 108972 108992 := mixed_join (b:=108991) h19_20 h20_21
private theorem h18_21 : Mixed 108971 108992 := mixed_join (b:=108972) h18_19 h19_21
private theorem h21_22 : Mixed 108992 109001 := g108991
private theorem h22_23 : Mixed 109001 109002 := r109001
private theorem h23_24 : Mixed 109002 109013 := g109001
private theorem h22_24 : Mixed 109001 109013 := mixed_join (b:=109002) h22_23 h23_24
private theorem h21_24 : Mixed 108992 109013 := mixed_join (b:=109001) h21_22 h22_24
private theorem h18_24 : Mixed 108971 109013 := mixed_join (b:=108992) h18_21 h21_24
private theorem h12_24 : Mixed 108959 109013 := mixed_join (b:=108971) h12_18 h18_24
private theorem h0_24 : Mixed 108917 109013 := mixed_join (b:=108959) h0_12 h12_24
private theorem h24_25 : Mixed 109013 109014 := r109013
private theorem h25_26 : Mixed 109014 109037 := g109013
private theorem h26_27 : Mixed 109037 109038 := r109037
private theorem h25_27 : Mixed 109014 109038 := mixed_join (b:=109037) h25_26 h26_27
private theorem h24_27 : Mixed 109013 109038 := mixed_join (b:=109014) h24_25 h25_27
private theorem h27_28 : Mixed 109038 109049 := g109037
private theorem h28_29 : Mixed 109049 109050 := r109049
private theorem h29_30 : Mixed 109050 109063 := g109049
private theorem h28_30 : Mixed 109049 109063 := mixed_join (b:=109050) h28_29 h29_30
private theorem h27_30 : Mixed 109038 109063 := mixed_join (b:=109049) h27_28 h28_30
private theorem h24_30 : Mixed 109013 109063 := mixed_join (b:=109038) h24_27 h27_30
private theorem h30_31 : Mixed 109063 109064 := r109063
private theorem h31_32 : Mixed 109064 109073 := g109063
private theorem h32_33 : Mixed 109073 109074 := r109073
private theorem h31_33 : Mixed 109064 109074 := mixed_join (b:=109073) h31_32 h32_33
private theorem h30_33 : Mixed 109063 109074 := mixed_join (b:=109064) h30_31 h31_33
private theorem h33_34 : Mixed 109074 109097 := g109073
private theorem h34_35 : Mixed 109097 109098 := r109097
private theorem h35_36 : Mixed 109098 109103 := g109097
private theorem h34_36 : Mixed 109097 109103 := mixed_join (b:=109098) h34_35 h35_36
private theorem h33_36 : Mixed 109074 109103 := mixed_join (b:=109097) h33_34 h34_36
private theorem h30_36 : Mixed 109063 109103 := mixed_join (b:=109074) h30_33 h33_36
private theorem h24_36 : Mixed 109013 109103 := mixed_join (b:=109063) h24_30 h30_36
private theorem h36_37 : Mixed 109103 109104 := r109103
private theorem h37_38 : Mixed 109104 109111 := g109103
private theorem h38_39 : Mixed 109111 109112 := r109111
private theorem h37_39 : Mixed 109104 109112 := mixed_join (b:=109111) h37_38 h38_39
private theorem h36_39 : Mixed 109103 109112 := mixed_join (b:=109104) h36_37 h37_39
private theorem h39_40 : Mixed 109112 109121 := g109111
private theorem h40_41 : Mixed 109121 109122 := r109121
private theorem h41_42 : Mixed 109122 109133 := g109121
private theorem h40_42 : Mixed 109121 109133 := mixed_join (b:=109122) h40_41 h41_42
private theorem h39_42 : Mixed 109112 109133 := mixed_join (b:=109121) h39_40 h40_42
private theorem h36_42 : Mixed 109103 109133 := mixed_join (b:=109112) h36_39 h39_42
private theorem h42_43 : Mixed 109133 109134 := r109133
private theorem h43_44 : Mixed 109134 109139 := g109133
private theorem h44_45 : Mixed 109139 109140 := r109139
private theorem h43_45 : Mixed 109134 109140 := mixed_join (b:=109139) h43_44 h44_45
private theorem h42_45 : Mixed 109133 109140 := mixed_join (b:=109134) h42_43 h43_45
private theorem h45_46 : Mixed 109140 109141 := g109139
private theorem h46_47 : Mixed 109141 109142 := r109141
private theorem h47_48 : Mixed 109142 109147 := g109141
private theorem h46_48 : Mixed 109141 109147 := mixed_join (b:=109142) h46_47 h47_48
private theorem h45_48 : Mixed 109140 109147 := mixed_join (b:=109141) h45_46 h46_48
private theorem h42_48 : Mixed 109133 109147 := mixed_join (b:=109140) h42_45 h45_48
private theorem h36_48 : Mixed 109103 109147 := mixed_join (b:=109133) h36_42 h42_48
private theorem h24_48 : Mixed 109013 109147 := mixed_join (b:=109103) h24_36 h36_48
private theorem h0_48 : Mixed 108917 109147 := mixed_join (b:=109013) h0_24 h24_48
private theorem h48_49 : Mixed 109147 109148 := r109147
private theorem h49_50 : Mixed 109148 109159 := g109147
private theorem h50_51 : Mixed 109159 109160 := r109159
private theorem h49_51 : Mixed 109148 109160 := mixed_join (b:=109159) h49_50 h50_51
private theorem h48_51 : Mixed 109147 109160 := mixed_join (b:=109148) h48_49 h49_51
private theorem h51_52 : Mixed 109160 109169 := g109159
private theorem h52_53 : Mixed 109169 109170 := r109169
private theorem h53_54 : Mixed 109170 109171 := g109169
private theorem h52_54 : Mixed 109169 109171 := mixed_join (b:=109170) h52_53 h53_54
private theorem h51_54 : Mixed 109160 109171 := mixed_join (b:=109169) h51_52 h52_54
private theorem h48_54 : Mixed 109147 109171 := mixed_join (b:=109160) h48_51 h51_54
private theorem h54_55 : Mixed 109171 109172 := r109171
private theorem h55_56 : Mixed 109172 109199 := g109171
private theorem h56_57 : Mixed 109199 109200 := r109199
private theorem h55_57 : Mixed 109172 109200 := mixed_join (b:=109199) h55_56 h56_57
private theorem h54_57 : Mixed 109171 109200 := mixed_join (b:=109172) h54_55 h55_57
private theorem h57_58 : Mixed 109200 109201 := g109199
private theorem h58_59 : Mixed 109201 109202 := r109201
private theorem h59_60 : Mixed 109202 109211 := g109201
private theorem h58_60 : Mixed 109201 109211 := mixed_join (b:=109202) h58_59 h59_60
private theorem h57_60 : Mixed 109200 109211 := mixed_join (b:=109201) h57_58 h58_60
private theorem h54_60 : Mixed 109171 109211 := mixed_join (b:=109200) h54_57 h57_60
private theorem h48_60 : Mixed 109147 109211 := mixed_join (b:=109171) h48_54 h54_60
private theorem h60_61 : Mixed 109211 109212 := r109211
private theorem h61_62 : Mixed 109212 109229 := g109211
private theorem h62_63 : Mixed 109229 109230 := r109229
private theorem h61_63 : Mixed 109212 109230 := mixed_join (b:=109229) h61_62 h62_63
private theorem h60_63 : Mixed 109211 109230 := mixed_join (b:=109212) h60_61 h61_63
private theorem h63_64 : Mixed 109230 109253 := g109229
private theorem h64_65 : Mixed 109253 109254 := r109253
private theorem h65_66 : Mixed 109254 109267 := g109253
private theorem h64_66 : Mixed 109253 109267 := mixed_join (b:=109254) h64_65 h65_66
private theorem h63_66 : Mixed 109230 109267 := mixed_join (b:=109253) h63_64 h64_66
private theorem h60_66 : Mixed 109211 109267 := mixed_join (b:=109230) h60_63 h63_66
private theorem h66_67 : Mixed 109267 109268 := r109267
private theorem h67_68 : Mixed 109268 109279 := g109267
private theorem h68_69 : Mixed 109279 109280 := r109279
private theorem h67_69 : Mixed 109268 109280 := mixed_join (b:=109279) h67_68 h68_69
private theorem h66_69 : Mixed 109267 109280 := mixed_join (b:=109268) h66_67 h67_69
private theorem h69_70 : Mixed 109280 109297 := g109279
private theorem h70_71 : Mixed 109297 109298 := r109297
private theorem h71_72 : Mixed 109298 109303 := g109297
private theorem h70_72 : Mixed 109297 109303 := mixed_join (b:=109298) h70_71 h71_72
private theorem h69_72 : Mixed 109280 109303 := mixed_join (b:=109297) h69_70 h70_72
private theorem h66_72 : Mixed 109267 109303 := mixed_join (b:=109280) h66_69 h69_72
private theorem h60_72 : Mixed 109211 109303 := mixed_join (b:=109267) h60_66 h66_72
private theorem h48_72 : Mixed 109147 109303 := mixed_join (b:=109211) h48_60 h60_72
private theorem h72_73 : Mixed 109303 109304 := r109303
private theorem h73_74 : Mixed 109304 109313 := g109303
private theorem h74_75 : Mixed 109313 109314 := r109313
private theorem h73_75 : Mixed 109304 109314 := mixed_join (b:=109313) h73_74 h74_75
private theorem h72_75 : Mixed 109303 109314 := mixed_join (b:=109304) h72_73 h73_75
private theorem h75_76 : Mixed 109314 109321 := g109313
private theorem h76_77 : Mixed 109321 109322 := r109321
private theorem h77_78 : Mixed 109322 109331 := g109321
private theorem h76_78 : Mixed 109321 109331 := mixed_join (b:=109322) h76_77 h77_78
private theorem h75_78 : Mixed 109314 109331 := mixed_join (b:=109321) h75_76 h76_78
private theorem h72_78 : Mixed 109303 109331 := mixed_join (b:=109314) h72_75 h75_78
private theorem h78_79 : Mixed 109331 109332 := r109331
private theorem h79_80 : Mixed 109332 109357 := g109331
private theorem h80_81 : Mixed 109357 109358 := r109357
private theorem h79_81 : Mixed 109332 109358 := mixed_join (b:=109357) h79_80 h80_81
private theorem h78_81 : Mixed 109331 109358 := mixed_join (b:=109332) h78_79 h79_81
private theorem h81_82 : Mixed 109358 109363 := g109357
private theorem h82_83 : Mixed 109363 109364 := r109363
private theorem h83_84 : Mixed 109364 109367 := g109363
private theorem h82_84 : Mixed 109363 109367 := mixed_join (b:=109364) h82_83 h83_84
private theorem h81_84 : Mixed 109358 109367 := mixed_join (b:=109363) h81_82 h82_84
private theorem h78_84 : Mixed 109331 109367 := mixed_join (b:=109358) h78_81 h81_84
private theorem h72_84 : Mixed 109303 109367 := mixed_join (b:=109331) h72_78 h78_84
private theorem h84_85 : Mixed 109367 109368 := r109367
private theorem h85_86 : Mixed 109368 109379 := g109367
private theorem h86_87 : Mixed 109379 109380 := r109379
private theorem h85_87 : Mixed 109368 109380 := mixed_join (b:=109379) h85_86 h86_87
private theorem h84_87 : Mixed 109367 109380 := mixed_join (b:=109368) h84_85 h85_87
private theorem h87_88 : Mixed 109380 109387 := g109379
private theorem h88_89 : Mixed 109387 109388 := r109387
private theorem h89_90 : Mixed 109388 109391 := g109387
private theorem h88_90 : Mixed 109387 109391 := mixed_join (b:=109388) h88_89 h89_90
private theorem h87_90 : Mixed 109380 109391 := mixed_join (b:=109387) h87_88 h88_90
private theorem h84_90 : Mixed 109367 109391 := mixed_join (b:=109380) h84_87 h87_90
private theorem h90_91 : Mixed 109391 109392 := r109391
private theorem h91_92 : Mixed 109392 109397 := g109391
private theorem h92_93 : Mixed 109397 109398 := r109397
private theorem h91_93 : Mixed 109392 109398 := mixed_join (b:=109397) h91_92 h92_93
private theorem h90_93 : Mixed 109391 109398 := mixed_join (b:=109392) h90_91 h91_93
private theorem h93_94 : Mixed 109398 109423 := g109397
private theorem h94_95 : Mixed 109423 109424 := r109423
private theorem h95_96 : Mixed 109424 109433 := g109423
private theorem h94_96 : Mixed 109423 109433 := mixed_join (b:=109424) h94_95 h95_96
private theorem h93_96 : Mixed 109398 109433 := mixed_join (b:=109423) h93_94 h94_96
private theorem h90_96 : Mixed 109391 109433 := mixed_join (b:=109398) h90_93 h93_96
private theorem h84_96 : Mixed 109367 109433 := mixed_join (b:=109391) h84_90 h90_96
private theorem h72_96 : Mixed 109303 109433 := mixed_join (b:=109367) h72_84 h84_96
private theorem h48_96 : Mixed 109147 109433 := mixed_join (b:=109303) h48_72 h72_96
private theorem h0_96 : Mixed 108917 109433 := mixed_join (b:=109147) h0_48 h48_96
public theorem rows : Mixed 108917 109433 := h0_96
end ButheNumeric.Rect.RectGroup218
