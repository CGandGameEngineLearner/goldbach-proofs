module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup116
private theorem s53813x0_1 : Sum (candidate 53813) 1 177 421 := checked (by decide +kernel)
private theorem p53813x0_1 : Sum (page 53813) 0 32 17061 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53813x1_2 : Sum (page 53813) 32 32 (-13797) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53813x0_2 : Sum (page 53813) 0 64 3264 := join (a:=0) (n:=32) (m:=32) (z:=17061) (w:=(-13797)) p53813x0_1 p53813x1_2
private theorem p53813x2_3 : Sum (page 53813) 64 32 (-17607) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53813x3_4 : Sum (page 53813) 96 6 13746 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53813x2_4 : Sum (page 53813) 64 38 (-3861) := join (a:=64) (n:=32) (m:=6) (z:=(-17607)) (w:=13746) p53813x2_3 p53813x3_4
private theorem p53813x0_4 : Sum (page 53813) 0 102 (-597) := join (a:=0) (n:=64) (m:=38) (z:=3264) (w:=(-3861)) p53813x0_2 p53813x2_4
private theorem r53813 : Mixed 53813 53814 := rect_one (certify (K:=177) (blocks:=102) (s:=421) (t:=(-597)) (by decide +kernel) s53813x0_1 p53813x0_4 (by decide +kernel))
private theorem g53813 : Mixed 53814 53819 := from_sparse (skip_interval (n:=5) (w:=0x2018200a02) (by decide +kernel))
private theorem s53819x0_1 : Sum (candidate 53819) 1 177 378 := checked (by decide +kernel)
private theorem p53819x0_1 : Sum (page 53819) 0 32 17079 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53819x1_2 : Sum (page 53819) 32 32 (-13777) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53819x0_2 : Sum (page 53819) 0 64 3302 := join (a:=0) (n:=32) (m:=32) (z:=17079) (w:=(-13777)) p53819x0_1 p53819x1_2
private theorem p53819x2_3 : Sum (page 53819) 64 32 (-17610) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53819x3_4 : Sum (page 53819) 96 6 13754 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53819x2_4 : Sum (page 53819) 64 38 (-3856) := join (a:=64) (n:=32) (m:=6) (z:=(-17610)) (w:=13754) p53819x2_3 p53819x3_4
private theorem p53819x0_4 : Sum (page 53819) 0 102 (-554) := join (a:=0) (n:=64) (m:=38) (z:=3302) (w:=(-3856)) p53819x0_2 p53819x2_4
private theorem r53819 : Mixed 53819 53820 := rect_one (certify (K:=177) (blocks:=102) (s:=378) (t:=(-554)) (by decide +kernel) s53819x0_1 p53819x0_4 (by decide +kernel))
private theorem g53819 : Mixed 53820 53831 := from_sparse (skip_interval (n:=11) (w:=0x8120409808324001808d604) (by decide +kernel))
private theorem s53831x0_1 : Sum (candidate 53831) 1 177 334 := checked (by decide +kernel)
private theorem p53831x0_1 : Sum (page 53831) 0 32 17100 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53831x1_2 : Sum (page 53831) 32 32 (-13753) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53831x0_2 : Sum (page 53831) 0 64 3347 := join (a:=0) (n:=32) (m:=32) (z:=17100) (w:=(-13753)) p53831x0_1 p53831x1_2
private theorem p53831x2_3 : Sum (page 53831) 64 32 (-17593) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53831x3_4 : Sum (page 53831) 96 6 13736 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53831x2_4 : Sum (page 53831) 64 38 (-3857) := join (a:=64) (n:=32) (m:=6) (z:=(-17593)) (w:=13736) p53831x2_3 p53831x3_4
private theorem p53831x0_4 : Sum (page 53831) 0 102 (-510) := join (a:=0) (n:=64) (m:=38) (z:=3347) (w:=(-3857)) p53831x0_2 p53831x2_4
private theorem r53831 : Mixed 53831 53832 := rect_one (certify (K:=177) (blocks:=102) (s:=334) (t:=(-510)) (by decide +kernel) s53831x0_1 p53831x0_4 (by decide +kernel))
private theorem g53831 : Mixed 53832 53849 := from_sparse (skip_interval (n:=17) (w:=0x8048080a040b8080610088080e04018081a08) (by decide +kernel))
private theorem s53849x0_1 : Sum (candidate 53849) 1 179 380 := checked (by decide +kernel)
private theorem p53849x0_1 : Sum (page 53849) 0 32 17082 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53849x1_2 : Sum (page 53849) 32 32 (-13817) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53849x0_2 : Sum (page 53849) 0 64 3265 := join (a:=0) (n:=32) (m:=32) (z:=17082) (w:=(-13817)) p53849x0_1 p53849x1_2
private theorem p53849x2_3 : Sum (page 53849) 64 32 (-17559) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53849x3_4 : Sum (page 53849) 96 5 10693 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53849x2_4 : Sum (page 53849) 64 37 (-6866) := join (a:=64) (n:=32) (m:=5) (z:=(-17559)) (w:=10693) p53849x2_3 p53849x3_4
private theorem p53849x0_4 : Sum (page 53849) 0 101 (-3601) := join (a:=0) (n:=64) (m:=37) (z:=3265) (w:=(-6866)) p53849x0_2 p53849x2_4
private theorem r53849 : Mixed 53849 53850 := rect_one (certify (K:=179) (blocks:=101) (s:=380) (t:=(-3601)) (by decide +kernel) s53849x0_1 p53849x0_4 (by decide +kernel))
private theorem g53849 : Mixed 53850 53857 := from_sparse (skip_interval (n:=7) (w:=0x800a02018113a02) (by decide +kernel))
private theorem s53857x0_1 : Sum (candidate 53857) 1 179 355 := checked (by decide +kernel)
private theorem p53857x0_1 : Sum (page 53857) 0 32 17116 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53857x1_2 : Sum (page 53857) 32 32 (-13845) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53857x0_2 : Sum (page 53857) 0 64 3271 := join (a:=0) (n:=32) (m:=32) (z:=17116) (w:=(-13845)) p53857x0_1 p53857x1_2
private theorem p53857x2_3 : Sum (page 53857) 64 32 (-17549) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53857x3_4 : Sum (page 53857) 96 5 10702 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53857x2_4 : Sum (page 53857) 64 37 (-6847) := join (a:=64) (n:=32) (m:=5) (z:=(-17549)) (w:=10702) p53857x2_3 p53857x3_4
private theorem p53857x0_4 : Sum (page 53857) 0 101 (-3576) := join (a:=0) (n:=64) (m:=37) (z:=3271) (w:=(-6847)) p53857x0_2 p53857x2_4
private theorem r53857 : Mixed 53857 53858 := rect_one (certify (K:=179) (blocks:=101) (s:=355) (t:=(-3576)) (by decide +kernel) s53857x0_1 p53857x0_4 (by decide +kernel))
private theorem g53857 : Mixed 53858 53861 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s53861x0_1 : Sum (candidate 53861) 1 179 332 := checked (by decide +kernel)
private theorem p53861x0_1 : Sum (page 53861) 0 32 17133 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53861x1_2 : Sum (page 53861) 32 32 (-13821) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53861x0_2 : Sum (page 53861) 0 64 3312 := join (a:=0) (n:=32) (m:=32) (z:=17133) (w:=(-13821)) p53861x0_1 p53861x1_2
private theorem p53861x2_3 : Sum (page 53861) 64 32 (-17573) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53861x3_4 : Sum (page 53861) 96 5 10708 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53861x2_4 : Sum (page 53861) 64 37 (-6865) := join (a:=64) (n:=32) (m:=5) (z:=(-17573)) (w:=10708) p53861x2_3 p53861x3_4
private theorem p53861x0_4 : Sum (page 53861) 0 101 (-3553) := join (a:=0) (n:=64) (m:=37) (z:=3312) (w:=(-6865)) p53861x0_2 p53861x2_4
private theorem r53861 : Mixed 53861 53862 := rect_one (certify (K:=179) (blocks:=101) (s:=332) (t:=(-3553)) (by decide +kernel) s53861x0_1 p53861x0_4 (by decide +kernel))
private theorem g53861 : Mixed 53862 53881 := from_sparse (skip_interval (n:=19) (w:=0x200e0201810fa02088400602338101602288207a02) (by decide +kernel))
private theorem s53881x0_1 : Sum (candidate 53881) 1 179 333 := checked (by decide +kernel)
private theorem p53881x0_1 : Sum (page 53881) 0 32 17094 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53881x1_2 : Sum (page 53881) 32 32 (-13771) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53881x0_2 : Sum (page 53881) 0 64 3323 := join (a:=0) (n:=32) (m:=32) (z:=17094) (w:=(-13771)) p53881x0_1 p53881x1_2
private theorem p53881x2_3 : Sum (page 53881) 64 32 (-17569) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53881x3_4 : Sum (page 53881) 96 5 10692 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53881x2_4 : Sum (page 53881) 64 37 (-6877) := join (a:=64) (n:=32) (m:=5) (z:=(-17569)) (w:=10692) p53881x2_3 p53881x3_4
private theorem p53881x0_4 : Sum (page 53881) 0 101 (-3554) := join (a:=0) (n:=64) (m:=37) (z:=3323) (w:=(-6877)) p53881x0_2 p53881x2_4
private theorem r53881 : Mixed 53881 53882 := rect_one (certify (K:=179) (blocks:=101) (s:=333) (t:=(-3554)) (by decide +kernel) s53881x0_1 p53881x0_4 (by decide +kernel))
private theorem g53881 : Mixed 53882 53887 := from_sparse (skip_interval (n:=5) (w:=0x2028101202) (by decide +kernel))
private theorem s53887x0_1 : Sum (candidate 53887) 1 179 330 := checked (by decide +kernel)
private theorem p53887x0_1 : Sum (page 53887) 0 32 17082 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53887x1_2 : Sum (page 53887) 32 32 (-13774) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53887x0_2 : Sum (page 53887) 0 64 3308 := join (a:=0) (n:=32) (m:=32) (z:=17082) (w:=(-13774)) p53887x0_1 p53887x1_2
private theorem p53887x2_3 : Sum (page 53887) 64 32 (-17557) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53887x3_4 : Sum (page 53887) 96 5 10698 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53887x2_4 : Sum (page 53887) 64 37 (-6859) := join (a:=64) (n:=32) (m:=5) (z:=(-17557)) (w:=10698) p53887x2_3 p53887x3_4
private theorem p53887x0_4 : Sum (page 53887) 0 101 (-3551) := join (a:=0) (n:=64) (m:=37) (z:=3308) (w:=(-6859)) p53887x0_2 p53887x2_4
private theorem r53887 : Mixed 53887 53888 := rect_one (certify (K:=179) (blocks:=101) (s:=330) (t:=(-3551)) (by decide +kernel) s53887x0_1 p53887x0_4 (by decide +kernel))
private theorem g53887 : Mixed 53888 53891 := from_sparse (skip_interval (n:=3) (w:=0x80680) (by decide +kernel))
private theorem s53891x0_1 : Sum (candidate 53891) 1 179 310 := checked (by decide +kernel)
private theorem p53891x0_1 : Sum (page 53891) 0 32 17086 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53891x1_2 : Sum (page 53891) 32 32 (-13794) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53891x0_2 : Sum (page 53891) 0 64 3292 := join (a:=0) (n:=32) (m:=32) (z:=17086) (w:=(-13794)) p53891x0_1 p53891x1_2
private theorem p53891x2_3 : Sum (page 53891) 64 32 (-17536) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53891x3_4 : Sum (page 53891) 96 5 10713 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53891x2_4 : Sum (page 53891) 64 37 (-6823) := join (a:=64) (n:=32) (m:=5) (z:=(-17536)) (w:=10713) p53891x2_3 p53891x3_4
private theorem p53891x0_4 : Sum (page 53891) 0 101 (-3531) := join (a:=0) (n:=64) (m:=37) (z:=3292) (w:=(-6823)) p53891x0_2 p53891x2_4
private theorem r53891 : Mixed 53891 53892 := rect_one (certify (K:=179) (blocks:=101) (s:=310) (t:=(-3531)) (by decide +kernel) s53891x0_1 p53891x0_4 (by decide +kernel))
private theorem g53891 : Mixed 53892 53897 := from_sparse (skip_interval (n:=5) (w:=0x8018080e04) (by decide +kernel))
private theorem s53897x0_1 : Sum (candidate 53897) 1 179 297 := checked (by decide +kernel)
private theorem p53897x0_1 : Sum (page 53897) 0 32 17070 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53897x1_2 : Sum (page 53897) 32 32 (-13748) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53897x0_2 : Sum (page 53897) 0 64 3322 := join (a:=0) (n:=32) (m:=32) (z:=17070) (w:=(-13748)) p53897x0_1 p53897x1_2
private theorem p53897x2_3 : Sum (page 53897) 64 32 (-17540) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53897x3_4 : Sum (page 53897) 96 5 10700 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53897x2_4 : Sum (page 53897) 64 37 (-6840) := join (a:=64) (n:=32) (m:=5) (z:=(-17540)) (w:=10700) p53897x2_3 p53897x3_4
private theorem p53897x0_4 : Sum (page 53897) 0 101 (-3518) := join (a:=0) (n:=64) (m:=37) (z:=3322) (w:=(-6840)) p53897x0_2 p53897x2_4
private theorem r53897 : Mixed 53897 53898 := rect_one (certify (K:=179) (blocks:=101) (s:=297) (t:=(-3518)) (by decide +kernel) s53897x0_1 p53897x0_4 (by decide +kernel))
private theorem g53897 : Mixed 53898 53899 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s53899x0_1 : Sum (candidate 53899) 1 179 305 := checked (by decide +kernel)
private theorem p53899x0_1 : Sum (page 53899) 0 32 17070 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53899x1_2 : Sum (page 53899) 32 32 (-13758) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53899x0_2 : Sum (page 53899) 0 64 3312 := join (a:=0) (n:=32) (m:=32) (z:=17070) (w:=(-13758)) p53899x0_1 p53899x1_2
private theorem p53899x2_3 : Sum (page 53899) 64 32 (-17531) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53899x3_4 : Sum (page 53899) 96 5 10693 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53899x2_4 : Sum (page 53899) 64 37 (-6838) := join (a:=64) (n:=32) (m:=5) (z:=(-17531)) (w:=10693) p53899x2_3 p53899x3_4
private theorem p53899x0_4 : Sum (page 53899) 0 101 (-3526) := join (a:=0) (n:=64) (m:=37) (z:=3312) (w:=(-6838)) p53899x0_2 p53899x2_4
private theorem r53899 : Mixed 53899 53900 := rect_one (certify (K:=179) (blocks:=101) (s:=305) (t:=(-3526)) (by decide +kernel) s53899x0_1 p53899x0_4 (by decide +kernel))
private theorem g53899 : Mixed 53900 53917 := from_sparse (skip_interval (n:=17) (w:=0x4028080608058083e04018080a10098081204) (by decide +kernel))
private theorem s53917x0_1 : Sum (candidate 53917) 1 179 292 := checked (by decide +kernel)
private theorem p53917x0_1 : Sum (page 53917) 0 32 17080 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53917x1_2 : Sum (page 53917) 32 32 (-13718) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53917x0_2 : Sum (page 53917) 0 64 3362 := join (a:=0) (n:=32) (m:=32) (z:=17080) (w:=(-13718)) p53917x0_1 p53917x1_2
private theorem p53917x2_3 : Sum (page 53917) 64 32 (-17556) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53917x3_4 : Sum (page 53917) 96 5 10681 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53917x2_4 : Sum (page 53917) 64 37 (-6875) := join (a:=64) (n:=32) (m:=5) (z:=(-17556)) (w:=10681) p53917x2_3 p53917x3_4
private theorem p53917x0_4 : Sum (page 53917) 0 101 (-3513) := join (a:=0) (n:=64) (m:=37) (z:=3362) (w:=(-6875)) p53917x0_2 p53917x2_4
private theorem r53917 : Mixed 53917 53918 := rect_one (certify (K:=179) (blocks:=101) (s:=292) (t:=(-3513)) (by decide +kernel) s53917x0_1 p53917x0_4 (by decide +kernel))
private theorem g53917 : Mixed 53918 53923 := from_sparse (skip_interval (n:=5) (w:=0x2038803602) (by decide +kernel))
private theorem s53923x0_1 : Sum (candidate 53923) 1 179 279 := checked (by decide +kernel)
private theorem p53923x0_1 : Sum (page 53923) 0 32 17098 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53923x1_2 : Sum (page 53923) 32 32 (-13719) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53923x0_2 : Sum (page 53923) 0 64 3379 := join (a:=0) (n:=32) (m:=32) (z:=17098) (w:=(-13719)) p53923x0_1 p53923x1_2
private theorem p53923x2_3 : Sum (page 53923) 64 32 (-17559) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53923x3_4 : Sum (page 53923) 96 5 10680 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53923x2_4 : Sum (page 53923) 64 37 (-6879) := join (a:=64) (n:=32) (m:=5) (z:=(-17559)) (w:=10680) p53923x2_3 p53923x3_4
private theorem p53923x0_4 : Sum (page 53923) 0 101 (-3500) := join (a:=0) (n:=64) (m:=37) (z:=3379) (w:=(-6879)) p53923x0_2 p53923x2_4
private theorem r53923 : Mixed 53923 53924 := rect_one (certify (K:=179) (blocks:=101) (s:=279) (t:=(-3500)) (by decide +kernel) s53923x0_1 p53923x0_4 (by decide +kernel))
private theorem g53923 : Mixed 53924 53927 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s53927x0_1 : Sum (candidate 53927) 1 179 294 := checked (by decide +kernel)
private theorem p53927x0_1 : Sum (page 53927) 0 32 17108 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53927x1_2 : Sum (page 53927) 32 32 (-13754) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53927x0_2 : Sum (page 53927) 0 64 3354 := join (a:=0) (n:=32) (m:=32) (z:=17108) (w:=(-13754)) p53927x0_1 p53927x1_2
private theorem p53927x2_3 : Sum (page 53927) 64 32 (-17554) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53927x3_4 : Sum (page 53927) 96 5 10685 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53927x2_4 : Sum (page 53927) 64 37 (-6869) := join (a:=64) (n:=32) (m:=5) (z:=(-17554)) (w:=10685) p53927x2_3 p53927x3_4
private theorem p53927x0_4 : Sum (page 53927) 0 101 (-3515) := join (a:=0) (n:=64) (m:=37) (z:=3354) (w:=(-6869)) p53927x0_2 p53927x2_4
private theorem r53927 : Mixed 53927 53928 := rect_one (certify (K:=179) (blocks:=101) (s:=294) (t:=(-3515)) (by decide +kernel) s53927x0_1 p53927x0_4 (by decide +kernel))
private theorem g53927 : Mixed 53928 53939 := from_sparse (skip_interval (n:=11) (w:=0x81210028081604018098e08) (by decide +kernel))
private theorem s53939x0_1 : Sum (candidate 53939) 1 179 359 := checked (by decide +kernel)
private theorem p53939x0_1 : Sum (page 53939) 0 32 17039 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53939x1_2 : Sum (page 53939) 32 32 (-13751) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53939x0_2 : Sum (page 53939) 0 64 3288 := join (a:=0) (n:=32) (m:=32) (z:=17039) (w:=(-13751)) p53939x0_1 p53939x1_2
private theorem p53939x2_3 : Sum (page 53939) 64 32 (-17565) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53939x3_4 : Sum (page 53939) 96 5 10697 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53939x2_4 : Sum (page 53939) 64 37 (-6868) := join (a:=64) (n:=32) (m:=5) (z:=(-17565)) (w:=10697) p53939x2_3 p53939x3_4
private theorem p53939x0_4 : Sum (page 53939) 0 101 (-3580) := join (a:=0) (n:=64) (m:=37) (z:=3288) (w:=(-6868)) p53939x0_2 p53939x2_4
private theorem r53939 : Mixed 53939 53940 := rect_one (certify (K:=179) (blocks:=101) (s:=359) (t:=(-3580)) (by decide +kernel) s53939x0_1 p53939x0_4 (by decide +kernel))
private theorem g53939 : Mixed 53940 53951 := from_sparse (skip_interval (n:=11) (w:=0x80604248080a08018082204) (by decide +kernel))
private theorem s53951x0_1 : Sum (candidate 53951) 1 179 336 := checked (by decide +kernel)
private theorem p53951x0_1 : Sum (page 53951) 0 32 17080 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53951x1_2 : Sum (page 53951) 32 32 (-13756) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53951x0_2 : Sum (page 53951) 0 64 3324 := join (a:=0) (n:=32) (m:=32) (z:=17080) (w:=(-13756)) p53951x0_1 p53951x1_2
private theorem p53951x2_3 : Sum (page 53951) 64 32 (-17572) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53951x3_4 : Sum (page 53951) 96 5 10691 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53951x2_4 : Sum (page 53951) 64 37 (-6881) := join (a:=64) (n:=32) (m:=5) (z:=(-17572)) (w:=10691) p53951x2_3 p53951x3_4
private theorem p53951x0_4 : Sum (page 53951) 0 101 (-3557) := join (a:=0) (n:=64) (m:=37) (z:=3324) (w:=(-6881)) p53951x0_2 p53951x2_4
private theorem r53951 : Mixed 53951 53952 := rect_one (certify (K:=179) (blocks:=101) (s:=336) (t:=(-3557)) (by decide +kernel) s53951x0_1 p53951x0_4 (by decide +kernel))
private theorem g53951 : Mixed 53952 53959 := from_sparse (skip_interval (n:=7) (w:=0x89e04048094640) (by decide +kernel))
private theorem s53959x0_1 : Sum (candidate 53959) 1 179 286 := checked (by decide +kernel)
private theorem p53959x0_1 : Sum (page 53959) 0 32 17086 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53959x1_2 : Sum (page 53959) 32 32 (-13754) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53959x0_2 : Sum (page 53959) 0 64 3332 := join (a:=0) (n:=32) (m:=32) (z:=17086) (w:=(-13754)) p53959x0_1 p53959x1_2
private theorem p53959x2_3 : Sum (page 53959) 64 32 (-17528) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53959x3_4 : Sum (page 53959) 96 5 10689 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53959x2_4 : Sum (page 53959) 64 37 (-6839) := join (a:=64) (n:=32) (m:=5) (z:=(-17528)) (w:=10689) p53959x2_3 p53959x3_4
private theorem p53959x0_4 : Sum (page 53959) 0 101 (-3507) := join (a:=0) (n:=64) (m:=37) (z:=3332) (w:=(-6839)) p53959x0_2 p53959x2_4
private theorem r53959 : Mixed 53959 53960 := rect_one (certify (K:=179) (blocks:=101) (s:=286) (t:=(-3507)) (by decide +kernel) s53959x0_1 p53959x0_4 (by decide +kernel))
private theorem g53959 : Mixed 53960 53987 := from_sparse (skip_interval (n:=27) (w:=0x80620128082e04018080e080c80836040f8083a10018080a04038080608) (by decide +kernel))
private theorem s53987x0_1 : Sum (candidate 53987) 1 179 281 := checked (by decide +kernel)
private theorem p53987x0_1 : Sum (page 53987) 0 32 17059 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53987x1_2 : Sum (page 53987) 32 32 (-13728) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53987x0_2 : Sum (page 53987) 0 64 3331 := join (a:=0) (n:=32) (m:=32) (z:=17059) (w:=(-13728)) p53987x0_1 p53987x1_2
private theorem p53987x2_3 : Sum (page 53987) 64 32 (-17472) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53987x3_4 : Sum (page 53987) 96 5 10639 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53987x2_4 : Sum (page 53987) 64 37 (-6833) := join (a:=64) (n:=32) (m:=5) (z:=(-17472)) (w:=10639) p53987x2_3 p53987x3_4
private theorem p53987x0_4 : Sum (page 53987) 0 101 (-3502) := join (a:=0) (n:=64) (m:=37) (z:=3331) (w:=(-6833)) p53987x0_2 p53987x2_4
private theorem r53987 : Mixed 53987 53988 := rect_one (certify (K:=179) (blocks:=101) (s:=281) (t:=(-3502)) (by decide +kernel) s53987x0_1 p53987x0_4 (by decide +kernel))
private theorem g53987 : Mixed 53988 53993 := from_sparse (skip_interval (n:=5) (w:=0x8048081a04) (by decide +kernel))
private theorem s53993x0_1 : Sum (candidate 53993) 1 179 319 := checked (by decide +kernel)
private theorem p53993x0_1 : Sum (page 53993) 0 32 17074 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53993x1_2 : Sum (page 53993) 32 32 (-13763) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53993x0_2 : Sum (page 53993) 0 64 3311 := join (a:=0) (n:=32) (m:=32) (z:=17074) (w:=(-13763)) p53993x0_1 p53993x1_2
private theorem p53993x2_3 : Sum (page 53993) 64 32 (-17485) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53993x3_4 : Sum (page 53993) 96 5 10634 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53993x2_4 : Sum (page 53993) 64 37 (-6851) := join (a:=64) (n:=32) (m:=5) (z:=(-17485)) (w:=10634) p53993x2_3 p53993x3_4
private theorem p53993x0_4 : Sum (page 53993) 0 101 (-3540) := join (a:=0) (n:=64) (m:=37) (z:=3311) (w:=(-6851)) p53993x0_2 p53993x2_4
private theorem r53993 : Mixed 53993 53994 := rect_one (certify (K:=179) (blocks:=101) (s:=319) (t:=(-3540)) (by decide +kernel) s53993x0_1 p53993x0_4 (by decide +kernel))
private theorem g53993 : Mixed 53994 54001 := from_sparse (skip_interval (n:=7) (w:=0x401602018100a02) (by decide +kernel))
private theorem s54001x0_1 : Sum (candidate 54001) 1 179 320 := checked (by decide +kernel)
private theorem p54001x0_1 : Sum (page 54001) 0 32 17078 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54001x1_2 : Sum (page 54001) 32 32 (-13765) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54001x0_2 : Sum (page 54001) 0 64 3313 := join (a:=0) (n:=32) (m:=32) (z:=17078) (w:=(-13765)) p54001x0_1 p54001x1_2
private theorem p54001x2_3 : Sum (page 54001) 64 32 (-17492) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54001x3_4 : Sum (page 54001) 96 5 10638 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54001x2_4 : Sum (page 54001) 64 37 (-6854) := join (a:=64) (n:=32) (m:=5) (z:=(-17492)) (w:=10638) p54001x2_3 p54001x3_4
private theorem p54001x0_4 : Sum (page 54001) 0 101 (-3541) := join (a:=0) (n:=64) (m:=37) (z:=3313) (w:=(-6854)) p54001x0_2 p54001x2_4
private theorem r54001 : Mixed 54001 54002 := rect_one (certify (K:=179) (blocks:=101) (s:=320) (t:=(-3541)) (by decide +kernel) s54001x0_1 p54001x0_4 (by decide +kernel))
private theorem g54001 : Mixed 54002 54011 := from_sparse (skip_interval (n:=9) (w:=0x2048206a02028100602) (by decide +kernel))
private theorem s54011x0_1 : Sum (candidate 54011) 1 179 413 := checked (by decide +kernel)
private theorem p54011x0_1 : Sum (page 54011) 0 32 16987 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54011x1_2 : Sum (page 54011) 32 32 (-13710) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54011x0_2 : Sum (page 54011) 0 64 3277 := join (a:=0) (n:=32) (m:=32) (z:=16987) (w:=(-13710)) p54011x0_1 p54011x1_2
private theorem p54011x2_3 : Sum (page 54011) 64 32 (-17544) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54011x3_4 : Sum (page 54011) 96 5 10633 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54011x2_4 : Sum (page 54011) 64 37 (-6911) := join (a:=64) (n:=32) (m:=5) (z:=(-17544)) (w:=10633) p54011x2_3 p54011x3_4
private theorem p54011x0_4 : Sum (page 54011) 0 101 (-3634) := join (a:=0) (n:=64) (m:=37) (z:=3277) (w:=(-6911)) p54011x0_2 p54011x2_4
private theorem r54011 : Mixed 54011 54012 := rect_one (certify (K:=179) (blocks:=101) (s:=413) (t:=(-3634)) (by decide +kernel) s54011x0_1 p54011x0_4 (by decide +kernel))
private theorem g54011 : Mixed 54012 54013 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s54013x0_1 : Sum (candidate 54013) 1 179 424 := checked (by decide +kernel)
private theorem p54013x0_1 : Sum (page 54013) 0 32 16976 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54013x1_2 : Sum (page 54013) 32 32 (-13733) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54013x0_2 : Sum (page 54013) 0 64 3243 := join (a:=0) (n:=32) (m:=32) (z:=16976) (w:=(-13733)) p54013x0_1 p54013x1_2
private theorem p54013x2_3 : Sum (page 54013) 64 32 (-17525) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54013x3_4 : Sum (page 54013) 96 5 10637 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54013x2_4 : Sum (page 54013) 64 37 (-6888) := join (a:=64) (n:=32) (m:=5) (z:=(-17525)) (w:=10637) p54013x2_3 p54013x3_4
private theorem p54013x0_4 : Sum (page 54013) 0 101 (-3645) := join (a:=0) (n:=64) (m:=37) (z:=3243) (w:=(-6888)) p54013x0_2 p54013x2_4
private theorem r54013 : Mixed 54013 54014 := rect_one (certify (K:=179) (blocks:=101) (s:=424) (t:=(-3645)) (by decide +kernel) s54013x0_1 p54013x0_4 (by decide +kernel))
private theorem g54013 : Mixed 54014 54037 := from_sparse (skip_interval (n:=23) (w:=0x100a02018408e0230810a2020c820b202018100e0209b4c0602) (by decide +kernel))
private theorem s54037x0_1 : Sum (candidate 54037) 1 178 466 := checked (by decide +kernel)
private theorem p54037x0_1 : Sum (page 54037) 0 32 17104 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54037x1_2 : Sum (page 54037) 32 32 (-13819) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54037x0_2 : Sum (page 54037) 0 64 3285 := join (a:=0) (n:=32) (m:=32) (z:=17104) (w:=(-13819)) p54037x0_1 p54037x1_2
private theorem p54037x2_3 : Sum (page 54037) 64 32 (-17601) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54037x3_4 : Sum (page 54037) 96 5 10647 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54037x2_4 : Sum (page 54037) 64 37 (-6954) := join (a:=64) (n:=32) (m:=5) (z:=(-17601)) (w:=10647) p54037x2_3 p54037x3_4
private theorem p54037x0_4 : Sum (page 54037) 0 101 (-3669) := join (a:=0) (n:=64) (m:=37) (z:=3285) (w:=(-6954)) p54037x0_2 p54037x2_4
private theorem r54037 : Mixed 54037 54038 := rect_one (certify (K:=178) (blocks:=101) (s:=466) (t:=(-3669)) (by decide +kernel) s54037x0_1 p54037x0_4 (by decide +kernel))
private theorem g54037 : Mixed 54038 54049 := from_sparse (skip_interval (n:=11) (w:=0x806202048101602068200602) (by decide +kernel))
private theorem s54049x0_1 : Sum (candidate 54049) 1 178 449 := checked (by decide +kernel)
private theorem p54049x0_1 : Sum (page 54049) 0 32 17022 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54049x1_2 : Sum (page 54049) 32 32 (-13735) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54049x0_2 : Sum (page 54049) 0 64 3287 := join (a:=0) (n:=32) (m:=32) (z:=17022) (w:=(-13735)) p54049x0_1 p54049x1_2
private theorem p54049x2_3 : Sum (page 54049) 64 32 (-17569) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54049x3_4 : Sum (page 54049) 96 5 10630 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54049x2_4 : Sum (page 54049) 64 37 (-6939) := join (a:=64) (n:=32) (m:=5) (z:=(-17569)) (w:=10630) p54049x2_3 p54049x3_4
private theorem p54049x0_4 : Sum (page 54049) 0 101 (-3652) := join (a:=0) (n:=64) (m:=37) (z:=3287) (w:=(-6939)) p54049x0_2 p54049x2_4
private theorem r54049 : Mixed 54049 54050 := rect_one (certify (K:=178) (blocks:=101) (s:=449) (t:=(-3652)) (by decide +kernel) s54049x0_1 p54049x0_4 (by decide +kernel))
private theorem g54049 : Mixed 54050 54059 := from_sparse (skip_interval (n:=9) (w:=0x2018200a025f8100602) (by decide +kernel))
private theorem s54059x0_1 : Sum (candidate 54059) 1 178 403 := checked (by decide +kernel)
private theorem p54059x0_1 : Sum (page 54059) 0 32 17023 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54059x1_2 : Sum (page 54059) 32 32 (-13716) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54059x0_2 : Sum (page 54059) 0 64 3307 := join (a:=0) (n:=32) (m:=32) (z:=17023) (w:=(-13716)) p54059x0_1 p54059x1_2
private theorem p54059x2_3 : Sum (page 54059) 64 32 (-17530) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54059x3_4 : Sum (page 54059) 96 5 10617 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54059x2_4 : Sum (page 54059) 64 37 (-6913) := join (a:=64) (n:=32) (m:=5) (z:=(-17530)) (w:=10617) p54059x2_3 p54059x3_4
private theorem p54059x0_4 : Sum (page 54059) 0 101 (-3606) := join (a:=0) (n:=64) (m:=37) (z:=3307) (w:=(-6913)) p54059x0_2 p54059x2_4
private theorem r54059 : Mixed 54059 54060 := rect_one (certify (K:=178) (blocks:=101) (s:=403) (t:=(-3606)) (by decide +kernel) s54059x0_1 p54059x0_4 (by decide +kernel))
private theorem g54059 : Mixed 54060 54083 := from_sparse (skip_interval (n:=23) (w:=0x83640148082204018082e08458080604068080a10048080e04) (by decide +kernel))
private theorem s54083x0_1 : Sum (candidate 54083) 1 178 387 := checked (by decide +kernel)
private theorem p54083x0_1 : Sum (page 54083) 0 32 16985 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54083x1_2 : Sum (page 54083) 32 32 (-13674) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54083x0_2 : Sum (page 54083) 0 64 3311 := join (a:=0) (n:=32) (m:=32) (z:=16985) (w:=(-13674)) p54083x0_1 p54083x1_2
private theorem p54083x2_3 : Sum (page 54083) 64 32 (-17512) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54083x3_4 : Sum (page 54083) 96 5 10611 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54083x2_4 : Sum (page 54083) 64 37 (-6901) := join (a:=64) (n:=32) (m:=5) (z:=(-17512)) (w:=10611) p54083x2_3 p54083x3_4
private theorem p54083x0_4 : Sum (page 54083) 0 101 (-3590) := join (a:=0) (n:=64) (m:=37) (z:=3311) (w:=(-6901)) p54083x0_2 p54083x2_4
private theorem r54083 : Mixed 54083 54084 := rect_one (certify (K:=178) (blocks:=101) (s:=387) (t:=(-3590)) (by decide +kernel) s54083x0_1 p54083x0_4 (by decide +kernel))
private theorem g54083 : Mixed 54084 54091 := from_sparse (skip_interval (n:=7) (w:=0x80e08018080a04) (by decide +kernel))
private theorem s54091x0_1 : Sum (candidate 54091) 1 178 383 := checked (by decide +kernel)
private theorem p54091x0_1 : Sum (page 54091) 0 32 17006 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54091x1_2 : Sum (page 54091) 32 32 (-13710) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54091x0_2 : Sum (page 54091) 0 64 3296 := join (a:=0) (n:=32) (m:=32) (z:=17006) (w:=(-13710)) p54091x0_1 p54091x1_2
private theorem p54091x2_3 : Sum (page 54091) 64 32 (-17501) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54091x3_4 : Sum (page 54091) 96 5 10619 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54091x2_4 : Sum (page 54091) 64 37 (-6882) := join (a:=64) (n:=32) (m:=5) (z:=(-17501)) (w:=10619) p54091x2_3 p54091x3_4
private theorem p54091x0_4 : Sum (page 54091) 0 101 (-3586) := join (a:=0) (n:=64) (m:=37) (z:=3296) (w:=(-6882)) p54091x0_2 p54091x2_4
private theorem r54091 : Mixed 54091 54092 := rect_one (certify (K:=178) (blocks:=101) (s:=383) (t:=(-3586)) (by decide +kernel) s54091x0_1 p54091x0_4 (by decide +kernel))
private theorem g54091 : Mixed 54092 54101 := from_sparse (skip_interval (n:=9) (w:=0x4048085e10028080604) (by decide +kernel))
private theorem s54101x0_1 : Sum (candidate 54101) 1 178 369 := checked (by decide +kernel)
private theorem p54101x0_1 : Sum (page 54101) 0 32 17027 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54101x1_2 : Sum (page 54101) 32 32 (-13741) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54101x0_2 : Sum (page 54101) 0 64 3286 := join (a:=0) (n:=32) (m:=32) (z:=17027) (w:=(-13741)) p54101x0_1 p54101x1_2
private theorem p54101x2_3 : Sum (page 54101) 64 32 (-17486) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54101x3_4 : Sum (page 54101) 96 5 10628 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54101x2_4 : Sum (page 54101) 64 37 (-6858) := join (a:=64) (n:=32) (m:=5) (z:=(-17486)) (w:=10628) p54101x2_3 p54101x3_4
private theorem p54101x0_4 : Sum (page 54101) 0 101 (-3572) := join (a:=0) (n:=64) (m:=37) (z:=3286) (w:=(-6858)) p54101x0_2 p54101x2_4
private theorem r54101 : Mixed 54101 54102 := rect_one (certify (K:=178) (blocks:=101) (s:=369) (t:=(-3572)) (by decide +kernel) s54101x0_1 p54101x0_4 (by decide +kernel))
private theorem g54101 : Mixed 54102 54121 := from_sparse (skip_interval (n:=19) (w:=0x201a02048100a021a8800602058107a02018200e02) (by decide +kernel))
private theorem s54121x0_1 : Sum (candidate 54121) 1 178 332 := checked (by decide +kernel)
private theorem p54121x0_1 : Sum (page 54121) 0 32 16997 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54121x1_2 : Sum (page 54121) 32 32 (-13703) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54121x0_2 : Sum (page 54121) 0 64 3294 := join (a:=0) (n:=32) (m:=32) (z:=16997) (w:=(-13703)) p54121x0_1 p54121x1_2
private theorem p54121x2_3 : Sum (page 54121) 64 32 (-17459) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54121x3_4 : Sum (page 54121) 96 5 10630 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54121x2_4 : Sum (page 54121) 64 37 (-6829) := join (a:=64) (n:=32) (m:=5) (z:=(-17459)) (w:=10630) p54121x2_3 p54121x3_4
private theorem p54121x0_4 : Sum (page 54121) 0 101 (-3535) := join (a:=0) (n:=64) (m:=37) (z:=3294) (w:=(-6829)) p54121x0_2 p54121x2_4
private theorem r54121 : Mixed 54121 54122 := rect_one (certify (K:=178) (blocks:=101) (s:=332) (t:=(-3535)) (by decide +kernel) s54121x0_1 p54121x0_4 (by decide +kernel))
private theorem g54121 : Mixed 54122 54133 := from_sparse (skip_interval (n:=11) (w:=0x100e0201840e2023e8100602) (by decide +kernel))
private theorem s54133x0_1 : Sum (candidate 54133) 1 178 328 := checked (by decide +kernel)
private theorem p54133x0_1 : Sum (page 54133) 0 32 17048 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54133x1_2 : Sum (page 54133) 32 32 (-13732) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54133x0_2 : Sum (page 54133) 0 64 3316 := join (a:=0) (n:=32) (m:=32) (z:=17048) (w:=(-13732)) p54133x0_1 p54133x1_2
private theorem p54133x2_3 : Sum (page 54133) 64 32 (-17469) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54133x3_4 : Sum (page 54133) 96 5 10622 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54133x2_4 : Sum (page 54133) 64 37 (-6847) := join (a:=64) (n:=32) (m:=5) (z:=(-17469)) (w:=10622) p54133x2_3 p54133x3_4
private theorem p54133x0_4 : Sum (page 54133) 0 101 (-3531) := join (a:=0) (n:=64) (m:=37) (z:=3316) (w:=(-6847)) p54133x0_2 p54133x2_4
private theorem r54133 : Mixed 54133 54134 := rect_one (certify (K:=178) (blocks:=101) (s:=328) (t:=(-3531)) (by decide +kernel) s54133x0_1 p54133x0_4 (by decide +kernel))
private theorem g54133 : Mixed 54134 54139 := from_sparse (skip_interval (n:=5) (w:=0x2158203602) (by decide +kernel))
private theorem s54139x0_1 : Sum (candidate 54139) 1 178 289 := checked (by decide +kernel)
private theorem p54139x0_1 : Sum (page 54139) 0 32 17027 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54139x1_2 : Sum (page 54139) 32 32 (-13706) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54139x0_2 : Sum (page 54139) 0 64 3321 := join (a:=0) (n:=32) (m:=32) (z:=17027) (w:=(-13706)) p54139x0_1 p54139x1_2
private theorem p54139x2_3 : Sum (page 54139) 64 32 (-17442) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54139x3_4 : Sum (page 54139) 96 5 10629 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54139x2_4 : Sum (page 54139) 64 37 (-6813) := join (a:=64) (n:=32) (m:=5) (z:=(-17442)) (w:=10629) p54139x2_3 p54139x3_4
private theorem p54139x0_4 : Sum (page 54139) 0 101 (-3492) := join (a:=0) (n:=64) (m:=37) (z:=3321) (w:=(-6813)) p54139x0_2 p54139x2_4
private theorem r54139 : Mixed 54139 54140 := rect_one (certify (K:=178) (blocks:=101) (s:=289) (t:=(-3492)) (by decide +kernel) s54139x0_1 p54139x0_4 (by decide +kernel))
private theorem g54139 : Mixed 54140 54151 := from_sparse (skip_interval (n:=11) (w:=0x95a04018080a800e8080604) (by decide +kernel))
private theorem s54151x0_1 : Sum (candidate 54151) 1 178 292 := checked (by decide +kernel)
private theorem p54151x0_1 : Sum (page 54151) 0 32 16978 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54151x1_2 : Sum (page 54151) 32 32 (-13679) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54151x0_2 : Sum (page 54151) 0 64 3299 := join (a:=0) (n:=32) (m:=32) (z:=16978) (w:=(-13679)) p54151x0_1 p54151x1_2
private theorem p54151x2_3 : Sum (page 54151) 64 32 (-17435) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54151x3_4 : Sum (page 54151) 96 5 10641 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54151x2_4 : Sum (page 54151) 64 37 (-6794) := join (a:=64) (n:=32) (m:=5) (z:=(-17435)) (w:=10641) p54151x2_3 p54151x3_4
private theorem p54151x0_4 : Sum (page 54151) 0 101 (-3495) := join (a:=0) (n:=64) (m:=37) (z:=3299) (w:=(-6794)) p54151x0_2 p54151x2_4
private theorem r54151 : Mixed 54151 54152 := rect_one (certify (K:=178) (blocks:=101) (s:=292) (t:=(-3495)) (by decide +kernel) s54151x0_1 p54151x0_4 (by decide +kernel))
private theorem g54151 : Mixed 54152 54163 := from_sparse (skip_interval (n:=11) (w:=0x85210018083e04028081208) (by decide +kernel))
private theorem s54163x0_1 : Sum (candidate 54163) 1 178 241 := checked (by decide +kernel)
private theorem p54163x0_1 : Sum (page 54163) 0 32 17011 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54163x1_2 : Sum (page 54163) 32 32 (-13669) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54163x0_2 : Sum (page 54163) 0 64 3342 := join (a:=0) (n:=32) (m:=32) (z:=17011) (w:=(-13669)) p54163x0_1 p54163x1_2
private theorem p54163x2_3 : Sum (page 54163) 64 32 (-17428) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54163x3_4 : Sum (page 54163) 96 5 10642 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54163x2_4 : Sum (page 54163) 64 37 (-6786) := join (a:=64) (n:=32) (m:=5) (z:=(-17428)) (w:=10642) p54163x2_3 p54163x3_4
private theorem p54163x0_4 : Sum (page 54163) 0 101 (-3444) := join (a:=0) (n:=64) (m:=37) (z:=3342) (w:=(-6786)) p54163x0_2 p54163x2_4
private theorem r54163 : Mixed 54163 54164 := rect_one (certify (K:=178) (blocks:=101) (s:=241) (t:=(-3444)) (by decide +kernel) s54163x0_1 p54163x0_4 (by decide +kernel))
private theorem g54163 : Mixed 54164 54167 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s54167x0_1 : Sum (candidate 54167) 1 178 267 := checked (by decide +kernel)
private theorem p54167x0_1 : Sum (page 54167) 0 32 16980 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54167x1_2 : Sum (page 54167) 32 32 (-13685) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54167x0_2 : Sum (page 54167) 0 64 3295 := join (a:=0) (n:=32) (m:=32) (z:=16980) (w:=(-13685)) p54167x0_1 p54167x1_2
private theorem p54167x2_3 : Sum (page 54167) 64 32 (-17409) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54167x3_4 : Sum (page 54167) 96 5 10644 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54167x2_4 : Sum (page 54167) 64 37 (-6765) := join (a:=64) (n:=32) (m:=5) (z:=(-17409)) (w:=10644) p54167x2_3 p54167x3_4
private theorem p54167x0_4 : Sum (page 54167) 0 101 (-3470) := join (a:=0) (n:=64) (m:=37) (z:=3295) (w:=(-6765)) p54167x0_2 p54167x2_4
private theorem r54167 : Mixed 54167 54168 := rect_one (certify (K:=178) (blocks:=101) (s:=267) (t:=(-3470)) (by decide +kernel) s54167x0_1 p54167x0_4 (by decide +kernel))
private theorem g54167 : Mixed 54168 54181 := from_sparse (skip_interval (n:=13) (w:=0x40880806200c8080e04048082608) (by decide +kernel))
private theorem s54181x0_1 : Sum (candidate 54181) 1 178 341 := checked (by decide +kernel)
private theorem p54181x0_1 : Sum (page 54181) 0 32 16974 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54181x1_2 : Sum (page 54181) 32 32 (-13738) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54181x0_2 : Sum (page 54181) 0 64 3236 := join (a:=0) (n:=32) (m:=32) (z:=16974) (w:=(-13738)) p54181x0_1 p54181x1_2
private theorem p54181x2_3 : Sum (page 54181) 64 32 (-17428) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54181x3_4 : Sum (page 54181) 96 5 10648 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54181x2_4 : Sum (page 54181) 64 37 (-6780) := join (a:=64) (n:=32) (m:=5) (z:=(-17428)) (w:=10648) p54181x2_3 p54181x3_4
private theorem p54181x0_4 : Sum (page 54181) 0 101 (-3544) := join (a:=0) (n:=64) (m:=37) (z:=3236) (w:=(-6780)) p54181x0_2 p54181x2_4
private theorem r54181 : Mixed 54181 54182 := rect_one (certify (K:=178) (blocks:=101) (s:=341) (t:=(-3544)) (by decide +kernel) s54181x0_1 p54181x0_4 (by decide +kernel))
private theorem g54181 : Mixed 54182 54193 := from_sparse (skip_interval (n:=11) (w:=0x405e026f8100e02028200602) (by decide +kernel))
private theorem s54193x0_1 : Sum (candidate 54193) 1 178 271 := checked (by decide +kernel)
private theorem p54193x0_1 : Sum (page 54193) 0 32 16988 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54193x1_2 : Sum (page 54193) 32 32 (-13690) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54193x0_2 : Sum (page 54193) 0 64 3298 := join (a:=0) (n:=32) (m:=32) (z:=16988) (w:=(-13690)) p54193x0_1 p54193x1_2
private theorem p54193x2_3 : Sum (page 54193) 64 32 (-17413) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54193x3_4 : Sum (page 54193) 96 5 10641 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54193x2_4 : Sum (page 54193) 64 37 (-6772) := join (a:=64) (n:=32) (m:=5) (z:=(-17413)) (w:=10641) p54193x2_3 p54193x3_4
private theorem p54193x0_4 : Sum (page 54193) 0 101 (-3474) := join (a:=0) (n:=64) (m:=37) (z:=3298) (w:=(-6772)) p54193x0_2 p54193x2_4
private theorem r54193 : Mixed 54193 54194 := rect_one (certify (K:=178) (blocks:=101) (s:=271) (t:=(-3474)) (by decide +kernel) s54193x0_1 p54193x0_4 (by decide +kernel))
private theorem g54193 : Mixed 54194 54217 := from_sparse (skip_interval (n:=23) (w:=0x200a02018102e024b900120202810860201820a602058100602) (by decide +kernel))
private theorem s54217x0_1 : Sum (candidate 54217) 1 178 320 := checked (by decide +kernel)
private theorem p54217x0_1 : Sum (page 54217) 0 32 16972 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54217x1_2 : Sum (page 54217) 32 32 (-13643) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54217x0_2 : Sum (page 54217) 0 64 3329 := join (a:=0) (n:=32) (m:=32) (z:=16972) (w:=(-13643)) p54217x0_1 p54217x1_2
private theorem p54217x2_3 : Sum (page 54217) 64 32 (-17477) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54217x3_4 : Sum (page 54217) 96 5 10625 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54217x2_4 : Sum (page 54217) 64 37 (-6852) := join (a:=64) (n:=32) (m:=5) (z:=(-17477)) (w:=10625) p54217x2_3 p54217x3_4
private theorem p54217x0_4 : Sum (page 54217) 0 101 (-3523) := join (a:=0) (n:=64) (m:=37) (z:=3329) (w:=(-6852)) p54217x0_2 p54217x2_4
private theorem r54217 : Mixed 54217 54218 := rect_one (certify (K:=178) (blocks:=101) (s:=320) (t:=(-3523)) (by decide +kernel) s54217x0_1 p54217x0_4 (by decide +kernel))
private theorem g54217 : Mixed 54218 54251 := from_sparse (skip_interval (n:=33) (w:=0x2018202202028103602058809202018100a0260820060203811a602048401a021d8100602) (by decide +kernel))
private theorem s54251x0_1 : Sum (candidate 54251) 1 178 410 := checked (by decide +kernel)
private theorem p54251x0_1 : Sum (page 54251) 0 32 16965 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54251x1_2 : Sum (page 54251) 32 32 (-13756) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54251x0_2 : Sum (page 54251) 0 64 3209 := join (a:=0) (n:=32) (m:=32) (z:=16965) (w:=(-13756)) p54251x0_1 p54251x1_2
private theorem p54251x2_3 : Sum (page 54251) 64 32 (-17458) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54251x3_4 : Sum (page 54251) 96 5 10636 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54251x2_4 : Sum (page 54251) 64 37 (-6822) := join (a:=64) (n:=32) (m:=5) (z:=(-17458)) (w:=10636) p54251x2_3 p54251x3_4
private theorem p54251x0_4 : Sum (page 54251) 0 101 (-3613) := join (a:=0) (n:=64) (m:=37) (z:=3209) (w:=(-6822)) p54251x0_2 p54251x2_4
private theorem r54251 : Mixed 54251 54252 := rect_one (certify (K:=178) (blocks:=101) (s:=410) (t:=(-3613)) (by decide +kernel) s54251x0_1 p54251x0_4 (by decide +kernel))
private theorem g54251 : Mixed 54252 54269 := from_sparse (skip_interval (n:=17) (w:=0x4018080a080580812040e8080e1001809c604) (by decide +kernel))
private theorem s54269x0_1 : Sum (candidate 54269) 1 178 400 := checked (by decide +kernel)
private theorem p54269x0_1 : Sum (page 54269) 0 32 16939 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54269x1_2 : Sum (page 54269) 32 32 (-13619) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54269x0_2 : Sum (page 54269) 0 64 3320 := join (a:=0) (n:=32) (m:=32) (z:=16939) (w:=(-13619)) p54269x0_1 p54269x1_2
private theorem p54269x2_3 : Sum (page 54269) 64 32 (-17529) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54269x3_4 : Sum (page 54269) 96 5 10606 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54269x2_4 : Sum (page 54269) 64 37 (-6923) := join (a:=64) (n:=32) (m:=5) (z:=(-17529)) (w:=10606) p54269x2_3 p54269x3_4
private theorem p54269x0_4 : Sum (page 54269) 0 101 (-3603) := join (a:=0) (n:=64) (m:=37) (z:=3320) (w:=(-6923)) p54269x0_2 p54269x2_4
private theorem r54269 : Mixed 54269 54270 := rect_one (certify (K:=178) (blocks:=101) (s:=400) (t:=(-3603)) (by decide +kernel) s54269x0_1 p54269x0_4 (by decide +kernel))
private theorem g54269 : Mixed 54270 54277 := from_sparse (skip_interval (n:=7) (w:=0x103202018d40e02) (by decide +kernel))
private theorem s54277x0_1 : Sum (candidate 54277) 1 178 409 := checked (by decide +kernel)
private theorem p54277x0_1 : Sum (page 54277) 0 32 16939 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54277x1_2 : Sum (page 54277) 32 32 (-13618) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54277x0_2 : Sum (page 54277) 0 64 3321 := join (a:=0) (n:=32) (m:=32) (z:=16939) (w:=(-13618)) p54277x0_1 p54277x1_2
private theorem p54277x2_3 : Sum (page 54277) 64 32 (-17517) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54277x3_4 : Sum (page 54277) 96 5 10584 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54277x2_4 : Sum (page 54277) 64 37 (-6933) := join (a:=64) (n:=32) (m:=5) (z:=(-17517)) (w:=10584) p54277x2_3 p54277x3_4
private theorem p54277x0_4 : Sum (page 54277) 0 101 (-3612) := join (a:=0) (n:=64) (m:=37) (z:=3321) (w:=(-6933)) p54277x0_2 p54277x2_4
private theorem r54277 : Mixed 54277 54278 := rect_one (certify (K:=178) (blocks:=101) (s:=409) (t:=(-3612)) (by decide +kernel) s54277x0_1 p54277x0_4 (by decide +kernel))
private theorem g54277 : Mixed 54278 54287 := from_sparse (skip_interval (n:=9) (w:=0x2018102602088201202) (by decide +kernel))
private theorem s54287x0_1 : Sum (candidate 54287) 1 178 382 := checked (by decide +kernel)
private theorem p54287x0_1 : Sum (page 54287) 0 32 17037 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54287x1_2 : Sum (page 54287) 32 32 (-13672) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54287x0_2 : Sum (page 54287) 0 64 3365 := join (a:=0) (n:=32) (m:=32) (z:=17037) (w:=(-13672)) p54287x0_1 p54287x1_2
private theorem p54287x2_3 : Sum (page 54287) 64 32 (-17525) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54287x3_4 : Sum (page 54287) 96 5 10575 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54287x2_4 : Sum (page 54287) 64 37 (-6950) := join (a:=64) (n:=32) (m:=5) (z:=(-17525)) (w:=10575) p54287x2_3 p54287x3_4
private theorem p54287x0_4 : Sum (page 54287) 0 101 (-3585) := join (a:=0) (n:=64) (m:=37) (z:=3365) (w:=(-6950)) p54287x0_2 p54287x2_4
private theorem r54287 : Mixed 54287 54288 := rect_one (certify (K:=178) (blocks:=101) (s:=382) (t:=(-3585)) (by decide +kernel) s54287x0_1 p54287x0_4 (by decide +kernel))
private theorem g54287 : Mixed 54288 54289 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s54289x0_1 : Sum (candidate 54289) 1 178 373 := checked (by decide +kernel)
private theorem p54289x0_1 : Sum (page 54289) 0 32 17037 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54289x1_2 : Sum (page 54289) 32 32 (-13660) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54289x0_2 : Sum (page 54289) 0 64 3377 := join (a:=0) (n:=32) (m:=32) (z:=17037) (w:=(-13660)) p54289x0_1 p54289x1_2
private theorem p54289x2_3 : Sum (page 54289) 64 32 (-17534) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54289x3_4 : Sum (page 54289) 96 5 10581 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54289x2_4 : Sum (page 54289) 64 37 (-6953) := join (a:=64) (n:=32) (m:=5) (z:=(-17534)) (w:=10581) p54289x2_3 p54289x3_4
private theorem p54289x0_4 : Sum (page 54289) 0 101 (-3576) := join (a:=0) (n:=64) (m:=37) (z:=3377) (w:=(-6953)) p54289x0_2 p54289x2_4
private theorem r54289 : Mixed 54289 54290 := rect_one (certify (K:=178) (blocks:=101) (s:=373) (t:=(-3576)) (by decide +kernel) s54289x0_1 p54289x0_4 (by decide +kernel))
private theorem g54289 : Mixed 54290 54293 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s54293x0_1 : Sum (candidate 54293) 1 178 369 := checked (by decide +kernel)
private theorem p54293x0_1 : Sum (page 54293) 0 32 16974 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54293x1_2 : Sum (page 54293) 32 32 (-13615) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54293x0_2 : Sum (page 54293) 0 64 3359 := join (a:=0) (n:=32) (m:=32) (z:=16974) (w:=(-13615)) p54293x0_1 p54293x1_2
private theorem p54293x2_3 : Sum (page 54293) 64 32 (-17507) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54293x3_4 : Sum (page 54293) 96 5 10576 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54293x2_4 : Sum (page 54293) 64 37 (-6931) := join (a:=64) (n:=32) (m:=5) (z:=(-17507)) (w:=10576) p54293x2_3 p54293x3_4
private theorem p54293x0_4 : Sum (page 54293) 0 101 (-3572) := join (a:=0) (n:=64) (m:=37) (z:=3359) (w:=(-6931)) p54293x0_2 p54293x2_4
private theorem r54293 : Mixed 54293 54294 := rect_one (certify (K:=178) (blocks:=101) (s:=369) (t:=(-3572)) (by decide +kernel) s54293x0_1 p54293x0_4 (by decide +kernel))
private theorem g54293 : Mixed 54294 54311 := from_sparse (skip_interval (n:=17) (w:=0x2018101602028800602068100e020d8200a02) (by decide +kernel))
private theorem s54311x0_1 : Sum (candidate 54311) 1 178 343 := checked (by decide +kernel)
private theorem p54311x0_1 : Sum (page 54311) 0 32 16896 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54311x1_2 : Sum (page 54311) 32 32 (-13570) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54311x0_2 : Sum (page 54311) 0 64 3326 := join (a:=0) (n:=32) (m:=32) (z:=16896) (w:=(-13570)) p54311x0_1 p54311x1_2
private theorem p54311x2_3 : Sum (page 54311) 64 32 (-17458) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54311x3_4 : Sum (page 54311) 96 5 10586 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54311x2_4 : Sum (page 54311) 64 37 (-6872) := join (a:=64) (n:=32) (m:=5) (z:=(-17458)) (w:=10586) p54311x2_3 p54311x3_4
private theorem p54311x0_4 : Sum (page 54311) 0 101 (-3546) := join (a:=0) (n:=64) (m:=37) (z:=3326) (w:=(-6872)) p54311x0_2 p54311x2_4
private theorem r54311 : Mixed 54311 54312 := rect_one (certify (K:=178) (blocks:=101) (s:=343) (t:=(-3546)) (by decide +kernel) s54311x0_1 p54311x0_4 (by decide +kernel))
private theorem g54311 : Mixed 54312 54319 := from_sparse (skip_interval (n:=7) (w:=0x83a04048080e08) (by decide +kernel))
private theorem s54319x0_1 : Sum (candidate 54319) 1 178 334 := checked (by decide +kernel)
private theorem p54319x0_1 : Sum (page 54319) 0 32 16910 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54319x1_2 : Sum (page 54319) 32 32 (-13606) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54319x0_2 : Sum (page 54319) 0 64 3304 := join (a:=0) (n:=32) (m:=32) (z:=16910) (w:=(-13606)) p54319x0_1 p54319x1_2
private theorem p54319x2_3 : Sum (page 54319) 64 32 (-17433) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54319x3_4 : Sum (page 54319) 96 5 10592 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54319x2_4 : Sum (page 54319) 64 37 (-6841) := join (a:=64) (n:=32) (m:=5) (z:=(-17433)) (w:=10592) p54319x2_3 p54319x3_4
private theorem p54319x0_4 : Sum (page 54319) 0 101 (-3537) := join (a:=0) (n:=64) (m:=37) (z:=3304) (w:=(-6841)) p54319x0_2 p54319x2_4
private theorem r54319 : Mixed 54319 54320 := rect_one (certify (K:=178) (blocks:=101) (s:=334) (t:=(-3537)) (by decide +kernel) s54319x0_1 p54319x0_4 (by decide +kernel))
private theorem g54319 : Mixed 54320 54323 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s54323x0_1 : Sum (candidate 54323) 1 177 345 := checked (by decide +kernel)
private theorem p54323x0_1 : Sum (page 54323) 0 32 16941 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54323x1_2 : Sum (page 54323) 32 32 (-13634) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54323x0_2 : Sum (page 54323) 0 64 3307 := join (a:=0) (n:=32) (m:=32) (z:=16941) (w:=(-13634)) p54323x0_1 p54323x1_2
private theorem p54323x2_3 : Sum (page 54323) 64 32 (-17424) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54323x3_4 : Sum (page 54323) 96 5 10587 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54323x2_4 : Sum (page 54323) 64 37 (-6837) := join (a:=64) (n:=32) (m:=5) (z:=(-17424)) (w:=10587) p54323x2_3 p54323x3_4
private theorem p54323x0_4 : Sum (page 54323) 0 101 (-3530) := join (a:=0) (n:=64) (m:=37) (z:=3307) (w:=(-6837)) p54323x0_2 p54323x2_4
private theorem r54323 : Mixed 54323 54324 := rect_one (certify (K:=177) (blocks:=101) (s:=345) (t:=(-3530)) (by decide +kernel) s54323x0_1 p54323x0_4 (by decide +kernel))
private theorem g54323 : Mixed 54324 54331 := from_sparse (skip_interval (n:=7) (w:=0x8f208018083204) (by decide +kernel))
private theorem s54331x0_1 : Sum (candidate 54331) 1 177 380 := checked (by decide +kernel)
private theorem p54331x0_1 : Sum (page 54331) 0 32 17004 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54331x1_2 : Sum (page 54331) 32 32 (-13712) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54331x0_2 : Sum (page 54331) 0 64 3292 := join (a:=0) (n:=32) (m:=32) (z:=17004) (w:=(-13712)) p54331x0_1 p54331x1_2
private theorem p54331x2_3 : Sum (page 54331) 64 32 (-17438) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54331x3_4 : Sum (page 54331) 96 5 10581 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54331x2_4 : Sum (page 54331) 64 37 (-6857) := join (a:=64) (n:=32) (m:=5) (z:=(-17438)) (w:=10581) p54331x2_3 p54331x3_4
private theorem p54331x0_4 : Sum (page 54331) 0 101 (-3565) := join (a:=0) (n:=64) (m:=37) (z:=3292) (w:=(-6857)) p54331x0_2 p54331x2_4
private theorem r54331 : Mixed 54331 54332 := rect_one (certify (K:=177) (blocks:=101) (s:=380) (t:=(-3565)) (by decide +kernel) s54331x0_1 p54331x0_4 (by decide +kernel))
private theorem g54331 : Mixed 54332 54347 := from_sparse (skip_interval (n:=15) (w:=0x806080f8086204018088640028081204) (by decide +kernel))
private theorem s54347x0_1 : Sum (candidate 54347) 1 177 417 := checked (by decide +kernel)
private theorem p54347x0_1 : Sum (page 54347) 0 32 16931 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54347x1_2 : Sum (page 54347) 32 32 (-13711) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54347x0_2 : Sum (page 54347) 0 64 3220 := join (a:=0) (n:=32) (m:=32) (z:=16931) (w:=(-13711)) p54347x0_1 p54347x1_2
private theorem p54347x2_3 : Sum (page 54347) 64 32 (-17393) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54347x3_4 : Sum (page 54347) 96 5 10571 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54347x2_4 : Sum (page 54347) 64 37 (-6822) := join (a:=64) (n:=32) (m:=5) (z:=(-17393)) (w:=10571) p54347x2_3 p54347x3_4
private theorem p54347x0_4 : Sum (page 54347) 0 101 (-3602) := join (a:=0) (n:=64) (m:=37) (z:=3220) (w:=(-6822)) p54347x0_2 p54347x2_4
private theorem r54347 : Mixed 54347 54348 := rect_one (certify (K:=177) (blocks:=101) (s:=417) (t:=(-3602)) (by decide +kernel) s54347x0_1 p54347x0_4 (by decide +kernel))
private theorem g54347 : Mixed 54348 54361 := from_sparse (skip_interval (n:=13) (w:=0x8098080604028081a10288082204) (by decide +kernel))
private theorem h0_1 : Mixed 53813 53814 := r53813
private theorem h1_2 : Mixed 53814 53819 := g53813
private theorem h2_3 : Mixed 53819 53820 := r53819
private theorem h1_3 : Mixed 53814 53820 := mixed_join (b:=53819) h1_2 h2_3
private theorem h0_3 : Mixed 53813 53820 := mixed_join (b:=53814) h0_1 h1_3
private theorem h3_4 : Mixed 53820 53831 := g53819
private theorem h4_5 : Mixed 53831 53832 := r53831
private theorem h5_6 : Mixed 53832 53849 := g53831
private theorem h4_6 : Mixed 53831 53849 := mixed_join (b:=53832) h4_5 h5_6
private theorem h3_6 : Mixed 53820 53849 := mixed_join (b:=53831) h3_4 h4_6
private theorem h0_6 : Mixed 53813 53849 := mixed_join (b:=53820) h0_3 h3_6
private theorem h6_7 : Mixed 53849 53850 := r53849
private theorem h7_8 : Mixed 53850 53857 := g53849
private theorem h8_9 : Mixed 53857 53858 := r53857
private theorem h7_9 : Mixed 53850 53858 := mixed_join (b:=53857) h7_8 h8_9
private theorem h6_9 : Mixed 53849 53858 := mixed_join (b:=53850) h6_7 h7_9
private theorem h9_10 : Mixed 53858 53861 := g53857
private theorem h10_11 : Mixed 53861 53862 := r53861
private theorem h11_12 : Mixed 53862 53881 := g53861
private theorem h10_12 : Mixed 53861 53881 := mixed_join (b:=53862) h10_11 h11_12
private theorem h9_12 : Mixed 53858 53881 := mixed_join (b:=53861) h9_10 h10_12
private theorem h6_12 : Mixed 53849 53881 := mixed_join (b:=53858) h6_9 h9_12
private theorem h0_12 : Mixed 53813 53881 := mixed_join (b:=53849) h0_6 h6_12
private theorem h12_13 : Mixed 53881 53882 := r53881
private theorem h13_14 : Mixed 53882 53887 := g53881
private theorem h14_15 : Mixed 53887 53888 := r53887
private theorem h13_15 : Mixed 53882 53888 := mixed_join (b:=53887) h13_14 h14_15
private theorem h12_15 : Mixed 53881 53888 := mixed_join (b:=53882) h12_13 h13_15
private theorem h15_16 : Mixed 53888 53891 := g53887
private theorem h16_17 : Mixed 53891 53892 := r53891
private theorem h17_18 : Mixed 53892 53897 := g53891
private theorem h16_18 : Mixed 53891 53897 := mixed_join (b:=53892) h16_17 h17_18
private theorem h15_18 : Mixed 53888 53897 := mixed_join (b:=53891) h15_16 h16_18
private theorem h12_18 : Mixed 53881 53897 := mixed_join (b:=53888) h12_15 h15_18
private theorem h18_19 : Mixed 53897 53898 := r53897
private theorem h19_20 : Mixed 53898 53899 := g53897
private theorem h20_21 : Mixed 53899 53900 := r53899
private theorem h19_21 : Mixed 53898 53900 := mixed_join (b:=53899) h19_20 h20_21
private theorem h18_21 : Mixed 53897 53900 := mixed_join (b:=53898) h18_19 h19_21
private theorem h21_22 : Mixed 53900 53917 := g53899
private theorem h22_23 : Mixed 53917 53918 := r53917
private theorem h23_24 : Mixed 53918 53923 := g53917
private theorem h22_24 : Mixed 53917 53923 := mixed_join (b:=53918) h22_23 h23_24
private theorem h21_24 : Mixed 53900 53923 := mixed_join (b:=53917) h21_22 h22_24
private theorem h18_24 : Mixed 53897 53923 := mixed_join (b:=53900) h18_21 h21_24
private theorem h12_24 : Mixed 53881 53923 := mixed_join (b:=53897) h12_18 h18_24
private theorem h0_24 : Mixed 53813 53923 := mixed_join (b:=53881) h0_12 h12_24
private theorem h24_25 : Mixed 53923 53924 := r53923
private theorem h25_26 : Mixed 53924 53927 := g53923
private theorem h26_27 : Mixed 53927 53928 := r53927
private theorem h25_27 : Mixed 53924 53928 := mixed_join (b:=53927) h25_26 h26_27
private theorem h24_27 : Mixed 53923 53928 := mixed_join (b:=53924) h24_25 h25_27
private theorem h27_28 : Mixed 53928 53939 := g53927
private theorem h28_29 : Mixed 53939 53940 := r53939
private theorem h29_30 : Mixed 53940 53951 := g53939
private theorem h28_30 : Mixed 53939 53951 := mixed_join (b:=53940) h28_29 h29_30
private theorem h27_30 : Mixed 53928 53951 := mixed_join (b:=53939) h27_28 h28_30
private theorem h24_30 : Mixed 53923 53951 := mixed_join (b:=53928) h24_27 h27_30
private theorem h30_31 : Mixed 53951 53952 := r53951
private theorem h31_32 : Mixed 53952 53959 := g53951
private theorem h32_33 : Mixed 53959 53960 := r53959
private theorem h31_33 : Mixed 53952 53960 := mixed_join (b:=53959) h31_32 h32_33
private theorem h30_33 : Mixed 53951 53960 := mixed_join (b:=53952) h30_31 h31_33
private theorem h33_34 : Mixed 53960 53987 := g53959
private theorem h34_35 : Mixed 53987 53988 := r53987
private theorem h35_36 : Mixed 53988 53993 := g53987
private theorem h34_36 : Mixed 53987 53993 := mixed_join (b:=53988) h34_35 h35_36
private theorem h33_36 : Mixed 53960 53993 := mixed_join (b:=53987) h33_34 h34_36
private theorem h30_36 : Mixed 53951 53993 := mixed_join (b:=53960) h30_33 h33_36
private theorem h24_36 : Mixed 53923 53993 := mixed_join (b:=53951) h24_30 h30_36
private theorem h36_37 : Mixed 53993 53994 := r53993
private theorem h37_38 : Mixed 53994 54001 := g53993
private theorem h38_39 : Mixed 54001 54002 := r54001
private theorem h37_39 : Mixed 53994 54002 := mixed_join (b:=54001) h37_38 h38_39
private theorem h36_39 : Mixed 53993 54002 := mixed_join (b:=53994) h36_37 h37_39
private theorem h39_40 : Mixed 54002 54011 := g54001
private theorem h40_41 : Mixed 54011 54012 := r54011
private theorem h41_42 : Mixed 54012 54013 := g54011
private theorem h40_42 : Mixed 54011 54013 := mixed_join (b:=54012) h40_41 h41_42
private theorem h39_42 : Mixed 54002 54013 := mixed_join (b:=54011) h39_40 h40_42
private theorem h36_42 : Mixed 53993 54013 := mixed_join (b:=54002) h36_39 h39_42
private theorem h42_43 : Mixed 54013 54014 := r54013
private theorem h43_44 : Mixed 54014 54037 := g54013
private theorem h44_45 : Mixed 54037 54038 := r54037
private theorem h43_45 : Mixed 54014 54038 := mixed_join (b:=54037) h43_44 h44_45
private theorem h42_45 : Mixed 54013 54038 := mixed_join (b:=54014) h42_43 h43_45
private theorem h45_46 : Mixed 54038 54049 := g54037
private theorem h46_47 : Mixed 54049 54050 := r54049
private theorem h47_48 : Mixed 54050 54059 := g54049
private theorem h46_48 : Mixed 54049 54059 := mixed_join (b:=54050) h46_47 h47_48
private theorem h45_48 : Mixed 54038 54059 := mixed_join (b:=54049) h45_46 h46_48
private theorem h42_48 : Mixed 54013 54059 := mixed_join (b:=54038) h42_45 h45_48
private theorem h36_48 : Mixed 53993 54059 := mixed_join (b:=54013) h36_42 h42_48
private theorem h24_48 : Mixed 53923 54059 := mixed_join (b:=53993) h24_36 h36_48
private theorem h0_48 : Mixed 53813 54059 := mixed_join (b:=53923) h0_24 h24_48
private theorem h48_49 : Mixed 54059 54060 := r54059
private theorem h49_50 : Mixed 54060 54083 := g54059
private theorem h50_51 : Mixed 54083 54084 := r54083
private theorem h49_51 : Mixed 54060 54084 := mixed_join (b:=54083) h49_50 h50_51
private theorem h48_51 : Mixed 54059 54084 := mixed_join (b:=54060) h48_49 h49_51
private theorem h51_52 : Mixed 54084 54091 := g54083
private theorem h52_53 : Mixed 54091 54092 := r54091
private theorem h53_54 : Mixed 54092 54101 := g54091
private theorem h52_54 : Mixed 54091 54101 := mixed_join (b:=54092) h52_53 h53_54
private theorem h51_54 : Mixed 54084 54101 := mixed_join (b:=54091) h51_52 h52_54
private theorem h48_54 : Mixed 54059 54101 := mixed_join (b:=54084) h48_51 h51_54
private theorem h54_55 : Mixed 54101 54102 := r54101
private theorem h55_56 : Mixed 54102 54121 := g54101
private theorem h56_57 : Mixed 54121 54122 := r54121
private theorem h55_57 : Mixed 54102 54122 := mixed_join (b:=54121) h55_56 h56_57
private theorem h54_57 : Mixed 54101 54122 := mixed_join (b:=54102) h54_55 h55_57
private theorem h57_58 : Mixed 54122 54133 := g54121
private theorem h58_59 : Mixed 54133 54134 := r54133
private theorem h59_60 : Mixed 54134 54139 := g54133
private theorem h58_60 : Mixed 54133 54139 := mixed_join (b:=54134) h58_59 h59_60
private theorem h57_60 : Mixed 54122 54139 := mixed_join (b:=54133) h57_58 h58_60
private theorem h54_60 : Mixed 54101 54139 := mixed_join (b:=54122) h54_57 h57_60
private theorem h48_60 : Mixed 54059 54139 := mixed_join (b:=54101) h48_54 h54_60
private theorem h60_61 : Mixed 54139 54140 := r54139
private theorem h61_62 : Mixed 54140 54151 := g54139
private theorem h62_63 : Mixed 54151 54152 := r54151
private theorem h61_63 : Mixed 54140 54152 := mixed_join (b:=54151) h61_62 h62_63
private theorem h60_63 : Mixed 54139 54152 := mixed_join (b:=54140) h60_61 h61_63
private theorem h63_64 : Mixed 54152 54163 := g54151
private theorem h64_65 : Mixed 54163 54164 := r54163
private theorem h65_66 : Mixed 54164 54167 := g54163
private theorem h64_66 : Mixed 54163 54167 := mixed_join (b:=54164) h64_65 h65_66
private theorem h63_66 : Mixed 54152 54167 := mixed_join (b:=54163) h63_64 h64_66
private theorem h60_66 : Mixed 54139 54167 := mixed_join (b:=54152) h60_63 h63_66
private theorem h66_67 : Mixed 54167 54168 := r54167
private theorem h67_68 : Mixed 54168 54181 := g54167
private theorem h68_69 : Mixed 54181 54182 := r54181
private theorem h67_69 : Mixed 54168 54182 := mixed_join (b:=54181) h67_68 h68_69
private theorem h66_69 : Mixed 54167 54182 := mixed_join (b:=54168) h66_67 h67_69
private theorem h69_70 : Mixed 54182 54193 := g54181
private theorem h70_71 : Mixed 54193 54194 := r54193
private theorem h71_72 : Mixed 54194 54217 := g54193
private theorem h70_72 : Mixed 54193 54217 := mixed_join (b:=54194) h70_71 h71_72
private theorem h69_72 : Mixed 54182 54217 := mixed_join (b:=54193) h69_70 h70_72
private theorem h66_72 : Mixed 54167 54217 := mixed_join (b:=54182) h66_69 h69_72
private theorem h60_72 : Mixed 54139 54217 := mixed_join (b:=54167) h60_66 h66_72
private theorem h48_72 : Mixed 54059 54217 := mixed_join (b:=54139) h48_60 h60_72
private theorem h72_73 : Mixed 54217 54218 := r54217
private theorem h73_74 : Mixed 54218 54251 := g54217
private theorem h74_75 : Mixed 54251 54252 := r54251
private theorem h73_75 : Mixed 54218 54252 := mixed_join (b:=54251) h73_74 h74_75
private theorem h72_75 : Mixed 54217 54252 := mixed_join (b:=54218) h72_73 h73_75
private theorem h75_76 : Mixed 54252 54269 := g54251
private theorem h76_77 : Mixed 54269 54270 := r54269
private theorem h77_78 : Mixed 54270 54277 := g54269
private theorem h76_78 : Mixed 54269 54277 := mixed_join (b:=54270) h76_77 h77_78
private theorem h75_78 : Mixed 54252 54277 := mixed_join (b:=54269) h75_76 h76_78
private theorem h72_78 : Mixed 54217 54277 := mixed_join (b:=54252) h72_75 h75_78
private theorem h78_79 : Mixed 54277 54278 := r54277
private theorem h79_80 : Mixed 54278 54287 := g54277
private theorem h80_81 : Mixed 54287 54288 := r54287
private theorem h79_81 : Mixed 54278 54288 := mixed_join (b:=54287) h79_80 h80_81
private theorem h78_81 : Mixed 54277 54288 := mixed_join (b:=54278) h78_79 h79_81
private theorem h81_82 : Mixed 54288 54289 := g54287
private theorem h82_83 : Mixed 54289 54290 := r54289
private theorem h83_84 : Mixed 54290 54293 := g54289
private theorem h82_84 : Mixed 54289 54293 := mixed_join (b:=54290) h82_83 h83_84
private theorem h81_84 : Mixed 54288 54293 := mixed_join (b:=54289) h81_82 h82_84
private theorem h78_84 : Mixed 54277 54293 := mixed_join (b:=54288) h78_81 h81_84
private theorem h72_84 : Mixed 54217 54293 := mixed_join (b:=54277) h72_78 h78_84
private theorem h84_85 : Mixed 54293 54294 := r54293
private theorem h85_86 : Mixed 54294 54311 := g54293
private theorem h86_87 : Mixed 54311 54312 := r54311
private theorem h85_87 : Mixed 54294 54312 := mixed_join (b:=54311) h85_86 h86_87
private theorem h84_87 : Mixed 54293 54312 := mixed_join (b:=54294) h84_85 h85_87
private theorem h87_88 : Mixed 54312 54319 := g54311
private theorem h88_89 : Mixed 54319 54320 := r54319
private theorem h89_90 : Mixed 54320 54323 := g54319
private theorem h88_90 : Mixed 54319 54323 := mixed_join (b:=54320) h88_89 h89_90
private theorem h87_90 : Mixed 54312 54323 := mixed_join (b:=54319) h87_88 h88_90
private theorem h84_90 : Mixed 54293 54323 := mixed_join (b:=54312) h84_87 h87_90
private theorem h90_91 : Mixed 54323 54324 := r54323
private theorem h91_92 : Mixed 54324 54331 := g54323
private theorem h92_93 : Mixed 54331 54332 := r54331
private theorem h91_93 : Mixed 54324 54332 := mixed_join (b:=54331) h91_92 h92_93
private theorem h90_93 : Mixed 54323 54332 := mixed_join (b:=54324) h90_91 h91_93
private theorem h93_94 : Mixed 54332 54347 := g54331
private theorem h94_95 : Mixed 54347 54348 := r54347
private theorem h95_96 : Mixed 54348 54361 := g54347
private theorem h94_96 : Mixed 54347 54361 := mixed_join (b:=54348) h94_95 h95_96
private theorem h93_96 : Mixed 54332 54361 := mixed_join (b:=54347) h93_94 h94_96
private theorem h90_96 : Mixed 54323 54361 := mixed_join (b:=54332) h90_93 h93_96
private theorem h84_96 : Mixed 54293 54361 := mixed_join (b:=54323) h84_90 h90_96
private theorem h72_96 : Mixed 54217 54361 := mixed_join (b:=54293) h72_84 h84_96
private theorem h48_96 : Mixed 54059 54361 := mixed_join (b:=54217) h48_72 h72_96
private theorem h0_96 : Mixed 53813 54361 := mixed_join (b:=54059) h0_48 h48_96
public theorem rows : Mixed 53813 54361 := h0_96
end ButheNumeric.Rect.RectGroup116
