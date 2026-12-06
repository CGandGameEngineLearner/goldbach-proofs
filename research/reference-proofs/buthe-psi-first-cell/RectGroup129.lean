module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup129
private theorem s60521x0_1 : Sum (candidate 60521) 1 168 (-77) := checked (by decide +kernel)
private theorem p60521x0_1 : Sum (page 60521) 0 32 15190 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60521x1_2 : Sum (page 60521) 32 32 (-12273) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60521x2_3 : Sum (page 60521) 64 32 (-15607) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60521x1_3 : Sum (page 60521) 32 64 (-27880) := join (a:=32) (n:=32) (m:=32) (z:=(-12273)) (w:=(-15607)) p60521x1_2 p60521x2_3
private theorem p60521x0_3 : Sum (page 60521) 0 96 (-12690) := join (a:=0) (n:=32) (m:=64) (z:=15190) (w:=(-27880)) p60521x0_1 p60521x1_3
private theorem r60521 : Mixed 60521 60522 := rect_one (certify (K:=168) (blocks:=96) (s:=(-77)) (t:=(-12690)) (by decide +kernel) s60521x0_1 p60521x0_3 (by decide +kernel))
private theorem g60521 : Mixed 60522 60527 := from_sparse (skip_interval (n:=5) (w:=0x2048103a02) (by decide +kernel))
private theorem s60527x0_1 : Sum (candidate 60527) 1 168 (-92) := checked (by decide +kernel)
private theorem p60527x0_1 : Sum (page 60527) 0 32 15200 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60527x1_2 : Sum (page 60527) 32 32 (-12258) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60527x2_3 : Sum (page 60527) 64 32 (-15617) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60527x1_3 : Sum (page 60527) 32 64 (-27875) := join (a:=32) (n:=32) (m:=32) (z:=(-12258)) (w:=(-15617)) p60527x1_2 p60527x2_3
private theorem p60527x0_3 : Sum (page 60527) 0 96 (-12675) := join (a:=0) (n:=32) (m:=64) (z:=15200) (w:=(-27875)) p60527x0_1 p60527x1_3
private theorem r60527 : Mixed 60527 60528 := rect_one (certify (K:=168) (blocks:=96) (s:=(-92)) (t:=(-12675)) (by decide +kernel) s60527x0_1 p60527x0_3 (by decide +kernel))
private theorem g60527 : Mixed 60528 60539 := from_sparse (skip_interval (n:=11) (w:=0x80608028081604018080e10) (by decide +kernel))
private theorem s60539x0_1 : Sum (candidate 60539) 1 168 (-57) := checked (by decide +kernel)
private theorem p60539x0_1 : Sum (page 60539) 0 32 15127 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60539x1_2 : Sum (page 60539) 32 32 (-12208) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60539x2_3 : Sum (page 60539) 64 32 (-15629) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60539x1_3 : Sum (page 60539) 32 64 (-27837) := join (a:=32) (n:=32) (m:=32) (z:=(-12208)) (w:=(-15629)) p60539x1_2 p60539x2_3
private theorem p60539x0_3 : Sum (page 60539) 0 96 (-12710) := join (a:=0) (n:=32) (m:=64) (z:=15127) (w:=(-27837)) p60539x0_1 p60539x1_3
private theorem r60539 : Mixed 60539 60540 := rect_one (certify (K:=168) (blocks:=96) (s:=(-57)) (t:=(-12710)) (by decide +kernel) s60539x0_1 p60539x0_3 (by decide +kernel))
private theorem g60539 : Mixed 60540 60589 := from_sparse (skip_interval (n:=49) (w:=0x4158080608178083a040480816200c8080604038084a08018080a042380836100b8080e040180826084b80806045f8080a80048081a04) (by decide +kernel))
private theorem s60589x0_1 : Sum (candidate 60589) 1 167 (-24) := checked (by decide +kernel)
private theorem p60589x0_1 : Sum (page 60589) 0 32 15182 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60589x1_2 : Sum (page 60589) 32 32 (-12269) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60589x2_3 : Sum (page 60589) 64 32 (-15580) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60589x1_3 : Sum (page 60589) 32 64 (-27849) := join (a:=32) (n:=32) (m:=32) (z:=(-12269)) (w:=(-15580)) p60589x1_2 p60589x2_3
private theorem p60589x0_3 : Sum (page 60589) 0 96 (-12667) := join (a:=0) (n:=32) (m:=64) (z:=15182) (w:=(-27849)) p60589x0_1 p60589x1_3
private theorem r60589 : Mixed 60589 60590 := rect_one (certify (K:=167) (blocks:=96) (s:=(-24)) (t:=(-12667)) (by decide +kernel) s60589x0_1 p60589x0_3 (by decide +kernel))
private theorem g60589 : Mixed 60590 60601 := from_sparse (skip_interval (n:=11) (w:=0x200e02048100a02068400602) (by decide +kernel))
private theorem s60601x0_1 : Sum (candidate 60601) 1 167 (-48) := checked (by decide +kernel)
private theorem p60601x0_1 : Sum (page 60601) 0 32 15184 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60601x1_2 : Sum (page 60601) 32 32 (-12237) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60601x2_3 : Sum (page 60601) 64 32 (-15590) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60601x1_3 : Sum (page 60601) 32 64 (-27827) := join (a:=32) (n:=32) (m:=32) (z:=(-12237)) (w:=(-15590)) p60601x1_2 p60601x2_3
private theorem p60601x0_3 : Sum (page 60601) 0 96 (-12643) := join (a:=0) (n:=32) (m:=64) (z:=15184) (w:=(-27827)) p60601x0_1 p60601x1_3
private theorem r60601 : Mixed 60601 60602 := rect_one (certify (K:=167) (blocks:=96) (s:=(-48)) (t:=(-12643)) (by decide +kernel) s60601x0_1 p60601x0_3 (by decide +kernel))
private theorem g60601 : Mixed 60602 60607 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s60607x0_1 : Sum (candidate 60607) 1 167 (-56) := checked (by decide +kernel)
private theorem p60607x0_1 : Sum (page 60607) 0 32 15191 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60607x1_2 : Sum (page 60607) 32 32 (-12245) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60607x2_3 : Sum (page 60607) 64 32 (-15581) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60607x1_3 : Sum (page 60607) 32 64 (-27826) := join (a:=32) (n:=32) (m:=32) (z:=(-12245)) (w:=(-15581)) p60607x1_2 p60607x2_3
private theorem p60607x0_3 : Sum (page 60607) 0 96 (-12635) := join (a:=0) (n:=32) (m:=64) (z:=15191) (w:=(-27826)) p60607x0_1 p60607x1_3
private theorem r60607 : Mixed 60607 60608 := rect_one (certify (K:=167) (blocks:=96) (s:=(-56)) (t:=(-12635)) (by decide +kernel) s60607x0_1 p60607x0_3 (by decide +kernel))
private theorem g60607 : Mixed 60608 60611 := from_sparse (skip_interval (n:=3) (w:=0x80640) (by decide +kernel))
private theorem s60611x0_1 : Sum (candidate 60611) 1 167 (-62) := checked (by decide +kernel)
private theorem p60611x0_1 : Sum (page 60611) 0 32 15187 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60611x1_2 : Sum (page 60611) 32 32 (-12222) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60611x2_3 : Sum (page 60611) 64 32 (-15594) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60611x1_3 : Sum (page 60611) 32 64 (-27816) := join (a:=32) (n:=32) (m:=32) (z:=(-12222)) (w:=(-15594)) p60611x1_2 p60611x2_3
private theorem p60611x0_3 : Sum (page 60611) 0 96 (-12629) := join (a:=0) (n:=32) (m:=64) (z:=15187) (w:=(-27816)) p60611x0_1 p60611x1_3
private theorem r60611 : Mixed 60611 60612 := rect_one (certify (K:=167) (blocks:=96) (s:=(-62)) (t:=(-12629)) (by decide +kernel) s60611x0_1 p60611x0_3 (by decide +kernel))
private theorem g60611 : Mixed 60612 60617 := from_sparse (skip_interval (n:=5) (w:=0x80d8086204) (by decide +kernel))
private theorem s60617x0_1 : Sum (candidate 60617) 1 167 (-36) := checked (by decide +kernel)
private theorem p60617x0_1 : Sum (page 60617) 0 32 15202 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60617x1_2 : Sum (page 60617) 32 32 (-12254) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60617x2_3 : Sum (page 60617) 64 32 (-15603) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60617x1_3 : Sum (page 60617) 32 64 (-27857) := join (a:=32) (n:=32) (m:=32) (z:=(-12254)) (w:=(-15603)) p60617x1_2 p60617x2_3
private theorem p60617x0_3 : Sum (page 60617) 0 96 (-12655) := join (a:=0) (n:=32) (m:=64) (z:=15202) (w:=(-27857)) p60617x0_1 p60617x1_3
private theorem r60617 : Mixed 60617 60618 := rect_one (certify (K:=167) (blocks:=96) (s:=(-36)) (t:=(-12655)) (by decide +kernel) s60617x0_1 p60617x0_3 (by decide +kernel))
private theorem g60617 : Mixed 60618 60623 := from_sparse (skip_interval (n:=5) (w:=0x2018101a02) (by decide +kernel))
private theorem s60623x0_1 : Sum (candidate 60623) 1 167 (-40) := checked (by decide +kernel)
private theorem p60623x0_1 : Sum (page 60623) 0 32 15214 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60623x1_2 : Sum (page 60623) 32 32 (-12248) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60623x2_3 : Sum (page 60623) 64 32 (-15617) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60623x1_3 : Sum (page 60623) 32 64 (-27865) := join (a:=32) (n:=32) (m:=32) (z:=(-12248)) (w:=(-15617)) p60623x1_2 p60623x2_3
private theorem p60623x0_3 : Sum (page 60623) 0 96 (-12651) := join (a:=0) (n:=32) (m:=64) (z:=15214) (w:=(-27865)) p60623x0_1 p60623x1_3
private theorem r60623 : Mixed 60623 60624 := rect_one (certify (K:=167) (blocks:=96) (s:=(-40)) (t:=(-12651)) (by decide +kernel) s60623x0_1 p60623x0_3 (by decide +kernel))
private theorem g60623 : Mixed 60624 60631 := from_sparse (skip_interval (n:=7) (w:=0x8260401808c210) (by decide +kernel))
private theorem s60631x0_1 : Sum (candidate 60631) 1 167 (-50) := checked (by decide +kernel)
private theorem p60631x0_1 : Sum (page 60631) 0 32 15223 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60631x1_2 : Sum (page 60631) 32 32 (-12259) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60631x2_3 : Sum (page 60631) 64 32 (-15605) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60631x1_3 : Sum (page 60631) 32 64 (-27864) := join (a:=32) (n:=32) (m:=32) (z:=(-12259)) (w:=(-15605)) p60631x1_2 p60631x2_3
private theorem p60631x0_3 : Sum (page 60631) 0 96 (-12641) := join (a:=0) (n:=32) (m:=64) (z:=15223) (w:=(-27864)) p60631x0_1 p60631x1_3
private theorem r60631 : Mixed 60631 60632 := rect_one (certify (K:=167) (blocks:=96) (s:=(-50)) (t:=(-12641)) (by decide +kernel) s60631x0_1 p60631x0_3 (by decide +kernel))
private theorem g60631 : Mixed 60632 60637 := from_sparse (skip_interval (n:=5) (w:=0x4028081208) (by decide +kernel))
private theorem s60637x0_1 : Sum (candidate 60637) 1 167 (-22) := checked (by decide +kernel)
private theorem p60637x0_1 : Sum (page 60637) 0 32 15197 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60637x1_2 : Sum (page 60637) 32 32 (-12248) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60637x2_3 : Sum (page 60637) 64 32 (-15618) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60637x1_3 : Sum (page 60637) 32 64 (-27866) := join (a:=32) (n:=32) (m:=32) (z:=(-12248)) (w:=(-15618)) p60637x1_2 p60637x2_3
private theorem p60637x0_3 : Sum (page 60637) 0 96 (-12669) := join (a:=0) (n:=32) (m:=64) (z:=15197) (w:=(-27866)) p60637x0_1 p60637x1_3
private theorem r60637 : Mixed 60637 60638 := rect_one (certify (K:=167) (blocks:=96) (s:=(-22)) (t:=(-12669)) (by decide +kernel) s60637x0_1 p60637x0_3 (by decide +kernel))
private theorem g60637 : Mixed 60638 60647 := from_sparse (skip_interval (n:=9) (w:=0x2018101602038800602) (by decide +kernel))
private theorem s60647x0_1 : Sum (candidate 60647) 1 167 (-25) := checked (by decide +kernel)
private theorem p60647x0_1 : Sum (page 60647) 0 32 15134 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60647x1_2 : Sum (page 60647) 32 32 (-12204) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60647x2_3 : Sum (page 60647) 64 32 (-15596) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60647x1_3 : Sum (page 60647) 32 64 (-27800) := join (a:=32) (n:=32) (m:=32) (z:=(-12204)) (w:=(-15596)) p60647x1_2 p60647x2_3
private theorem p60647x0_3 : Sum (page 60647) 0 96 (-12666) := join (a:=0) (n:=32) (m:=64) (z:=15134) (w:=(-27800)) p60647x0_1 p60647x1_3
private theorem r60647 : Mixed 60647 60648 := rect_one (certify (K:=167) (blocks:=96) (s:=(-25)) (t:=(-12666)) (by decide +kernel) s60647x0_1 p60647x0_3 (by decide +kernel))
private theorem g60647 : Mixed 60648 60649 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s60649x0_1 : Sum (candidate 60649) 1 167 (-11) := checked (by decide +kernel)
private theorem p60649x0_1 : Sum (page 60649) 0 32 15144 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60649x1_2 : Sum (page 60649) 32 32 (-12204) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60649x2_3 : Sum (page 60649) 64 32 (-15620) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60649x1_3 : Sum (page 60649) 32 64 (-27824) := join (a:=32) (n:=32) (m:=32) (z:=(-12204)) (w:=(-15620)) p60649x1_2 p60649x2_3
private theorem p60649x0_3 : Sum (page 60649) 0 96 (-12680) := join (a:=0) (n:=32) (m:=64) (z:=15144) (w:=(-27824)) p60649x0_1 p60649x1_3
private theorem r60649 : Mixed 60649 60650 := rect_one (certify (K:=167) (blocks:=96) (s:=(-11)) (t:=(-12680)) (by decide +kernel) s60649x0_1 p60649x0_3 (by decide +kernel))
private theorem g60649 : Mixed 60650 60659 := from_sparse (skip_interval (n:=9) (w:=0x2018400a02418101202) (by decide +kernel))
private theorem s60659x0_1 : Sum (candidate 60659) 1 167 (-45) := checked (by decide +kernel)
private theorem p60659x0_1 : Sum (page 60659) 0 32 15136 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60659x1_2 : Sum (page 60659) 32 32 (-12169) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60659x2_3 : Sum (page 60659) 64 32 (-15613) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60659x1_3 : Sum (page 60659) 32 64 (-27782) := join (a:=32) (n:=32) (m:=32) (z:=(-12169)) (w:=(-15613)) p60659x1_2 p60659x2_3
private theorem p60659x0_3 : Sum (page 60659) 0 96 (-12646) := join (a:=0) (n:=32) (m:=64) (z:=15136) (w:=(-27782)) p60659x0_1 p60659x1_3
private theorem r60659 : Mixed 60659 60660 := rect_one (certify (K:=167) (blocks:=96) (s:=(-45)) (t:=(-12646)) (by decide +kernel) s60659x0_1 p60659x0_3 (by decide +kernel))
private theorem g60659 : Mixed 60660 60661 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s60661x0_1 : Sum (candidate 60661) 1 167 (-67) := checked (by decide +kernel)
private theorem p60661x0_1 : Sum (page 60661) 0 32 15139 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60661x1_2 : Sum (page 60661) 32 32 (-12147) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60661x2_3 : Sum (page 60661) 64 32 (-15616) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60661x1_3 : Sum (page 60661) 32 64 (-27763) := join (a:=32) (n:=32) (m:=32) (z:=(-12147)) (w:=(-15616)) p60661x1_2 p60661x2_3
private theorem p60661x0_3 : Sum (page 60661) 0 96 (-12624) := join (a:=0) (n:=32) (m:=64) (z:=15139) (w:=(-27763)) p60661x0_1 p60661x1_3
private theorem r60661 : Mixed 60661 60662 := rect_one (certify (K:=167) (blocks:=96) (s:=(-67)) (t:=(-12624)) (by decide +kernel) s60661x0_1 p60661x0_3 (by decide +kernel))
private theorem g60661 : Mixed 60662 60679 := from_sparse (skip_interval (n:=17) (w:=0x217810060208bb55202288102602028200602) (by decide +kernel))
private theorem s60679x0_1 : Sum (candidate 60679) 1 167 5 := checked (by decide +kernel)
private theorem p60679x0_1 : Sum (page 60679) 0 32 15179 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60679x1_2 : Sum (page 60679) 32 32 (-12247) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60679x2_3 : Sum (page 60679) 64 32 (-15628) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60679x1_3 : Sum (page 60679) 32 64 (-27875) := join (a:=32) (n:=32) (m:=32) (z:=(-12247)) (w:=(-15628)) p60679x1_2 p60679x2_3
private theorem p60679x0_3 : Sum (page 60679) 0 96 (-12696) := join (a:=0) (n:=32) (m:=64) (z:=15179) (w:=(-27875)) p60679x0_1 p60679x1_3
private theorem r60679 : Mixed 60679 60680 := rect_one (certify (K:=167) (blocks:=96) (s:=5) (t:=(-12696)) (by decide +kernel) s60679x0_1 p60679x0_3 (by decide +kernel))
private theorem g60679 : Mixed 60680 60689 := from_sparse (skip_interval (n:=9) (w:=0x10048080a04038080608) (by decide +kernel))
private theorem s60689x0_1 : Sum (candidate 60689) 1 167 33 := checked (by decide +kernel)
private theorem p60689x0_1 : Sum (page 60689) 0 32 15207 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60689x1_2 : Sum (page 60689) 32 32 (-12300) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60689x2_3 : Sum (page 60689) 64 32 (-15631) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60689x1_3 : Sum (page 60689) 32 64 (-27931) := join (a:=32) (n:=32) (m:=32) (z:=(-12300)) (w:=(-15631)) p60689x1_2 p60689x2_3
private theorem p60689x0_3 : Sum (page 60689) 0 96 (-12724) := join (a:=0) (n:=32) (m:=64) (z:=15207) (w:=(-27931)) p60689x0_1 p60689x1_3
private theorem r60689 : Mixed 60689 60690 := rect_one (certify (K:=167) (blocks:=96) (s:=33) (t:=(-12724)) (by decide +kernel) s60689x0_1 p60689x0_3 (by decide +kernel))
private theorem g60689 : Mixed 60690 60703 := from_sparse (skip_interval (n:=13) (w:=0x2328100602038200a02018111202) (by decide +kernel))
private theorem s60703x0_1 : Sum (candidate 60703) 1 167 10 := checked (by decide +kernel)
private theorem p60703x0_1 : Sum (page 60703) 0 32 15177 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60703x1_2 : Sum (page 60703) 32 32 (-12269) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60703x2_3 : Sum (page 60703) 64 32 (-15609) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60703x1_3 : Sum (page 60703) 32 64 (-27878) := join (a:=32) (n:=32) (m:=32) (z:=(-12269)) (w:=(-15609)) p60703x1_2 p60703x2_3
private theorem p60703x0_3 : Sum (page 60703) 0 96 (-12701) := join (a:=0) (n:=32) (m:=64) (z:=15177) (w:=(-27878)) p60703x0_1 p60703x1_3
private theorem r60703 : Mixed 60703 60704 := rect_one (certify (K:=167) (blocks:=96) (s:=10) (t:=(-12701)) (by decide +kernel) s60703x0_1 p60703x0_3 (by decide +kernel))
private theorem g60703 : Mixed 60704 60719 := from_sparse (skip_interval (n:=15) (w:=0x8060402808da08018081604088081220) (by decide +kernel))
private theorem s60719x0_1 : Sum (candidate 60719) 1 167 (-36) := checked (by decide +kernel)
private theorem p60719x0_1 : Sum (page 60719) 0 32 15150 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60719x1_2 : Sum (page 60719) 32 32 (-12195) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60719x2_3 : Sum (page 60719) 64 32 (-15610) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60719x1_3 : Sum (page 60719) 32 64 (-27805) := join (a:=32) (n:=32) (m:=32) (z:=(-12195)) (w:=(-15610)) p60719x1_2 p60719x2_3
private theorem p60719x0_3 : Sum (page 60719) 0 96 (-12655) := join (a:=0) (n:=32) (m:=64) (z:=15150) (w:=(-27805)) p60719x0_1 p60719x1_3
private theorem r60719 : Mixed 60719 60720 := rect_one (certify (K:=167) (blocks:=96) (s:=(-36)) (t:=(-12655)) (by decide +kernel) s60719x0_1 p60719x0_3 (by decide +kernel))
private theorem g60719 : Mixed 60720 60727 := from_sparse (skip_interval (n:=7) (w:=0x832040d8085210) (by decide +kernel))
private theorem s60727x0_1 : Sum (candidate 60727) 1 167 (-55) := checked (by decide +kernel)
private theorem p60727x0_1 : Sum (page 60727) 0 32 15169 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60727x1_2 : Sum (page 60727) 32 32 (-12219) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60727x2_3 : Sum (page 60727) 64 32 (-15586) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60727x1_3 : Sum (page 60727) 32 64 (-27805) := join (a:=32) (n:=32) (m:=32) (z:=(-12219)) (w:=(-15586)) p60727x1_2 p60727x2_3
private theorem p60727x0_3 : Sum (page 60727) 0 96 (-12636) := join (a:=0) (n:=32) (m:=64) (z:=15169) (w:=(-27805)) p60727x0_1 p60727x1_3
private theorem r60727 : Mixed 60727 60728 := rect_one (certify (K:=167) (blocks:=96) (s:=(-55)) (t:=(-12636)) (by decide +kernel) s60727x0_1 p60727x0_3 (by decide +kernel))
private theorem g60727 : Mixed 60728 60733 := from_sparse (skip_interval (n:=5) (w:=0x4058080608) (by decide +kernel))
private theorem s60733x0_1 : Sum (candidate 60733) 1 167 (-81) := checked (by decide +kernel)
private theorem p60733x0_1 : Sum (page 60733) 0 32 15150 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60733x1_2 : Sum (page 60733) 32 32 (-12202) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60733x2_3 : Sum (page 60733) 64 32 (-15558) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60733x1_3 : Sum (page 60733) 32 64 (-27760) := join (a:=32) (n:=32) (m:=32) (z:=(-12202)) (w:=(-15558)) p60733x1_2 p60733x2_3
private theorem p60733x0_3 : Sum (page 60733) 0 96 (-12610) := join (a:=0) (n:=32) (m:=64) (z:=15150) (w:=(-27760)) p60733x0_1 p60733x1_3
private theorem r60733 : Mixed 60733 60734 := rect_one (certify (K:=167) (blocks:=96) (s:=(-81)) (t:=(-12610)) (by decide +kernel) s60733x0_1 p60733x0_3 (by decide +kernel))
private theorem g60733 : Mixed 60734 60737 := from_sparse (skip_interval (n:=3) (w:=0x1000602) (by decide +kernel))
private theorem s60737x0_1 : Sum (candidate 60737) 1 167 (-70) := checked (by decide +kernel)
private theorem p60737x0_1 : Sum (page 60737) 0 32 15158 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60737x1_2 : Sum (page 60737) 32 32 (-12216) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60737x2_3 : Sum (page 60737) 64 32 (-15563) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60737x1_3 : Sum (page 60737) 32 64 (-27779) := join (a:=32) (n:=32) (m:=32) (z:=(-12216)) (w:=(-15563)) p60737x1_2 p60737x2_3
private theorem p60737x0_3 : Sum (page 60737) 0 96 (-12621) := join (a:=0) (n:=32) (m:=64) (z:=15158) (w:=(-27779)) p60737x0_1 p60737x1_3
private theorem r60737 : Mixed 60737 60738 := rect_one (certify (K:=167) (blocks:=96) (s:=(-70)) (t:=(-12621)) (by decide +kernel) s60737x0_1 p60737x0_3 (by decide +kernel))
private theorem g60737 : Mixed 60738 60757 := from_sparse (skip_interval (n:=19) (w:=0x100a02018409e02068100602028202602048100e02) (by decide +kernel))
private theorem s60757x0_1 : Sum (candidate 60757) 1 167 (-36) := checked (by decide +kernel)
private theorem p60757x0_1 : Sum (page 60757) 0 32 15132 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60757x1_2 : Sum (page 60757) 32 32 (-12253) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60757x2_3 : Sum (page 60757) 64 32 (-15534) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60757x1_3 : Sum (page 60757) 32 64 (-27787) := join (a:=32) (n:=32) (m:=32) (z:=(-12253)) (w:=(-15534)) p60757x1_2 p60757x2_3
private theorem p60757x0_3 : Sum (page 60757) 0 96 (-12655) := join (a:=0) (n:=32) (m:=64) (z:=15132) (w:=(-27787)) p60757x0_1 p60757x1_3
private theorem r60757 : Mixed 60757 60758 := rect_one (certify (K:=167) (blocks:=96) (s:=(-36)) (t:=(-12655)) (by decide +kernel) s60757x0_1 p60757x0_3 (by decide +kernel))
private theorem g60757 : Mixed 60758 60761 := from_sparse (skip_interval (n:=3) (w:=0x201202) (by decide +kernel))
private theorem s60761x0_1 : Sum (candidate 60761) 1 167 (-20) := checked (by decide +kernel)
private theorem p60761x0_1 : Sum (page 60761) 0 32 15158 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60761x1_2 : Sum (page 60761) 32 32 (-12279) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60761x2_3 : Sum (page 60761) 64 32 (-15550) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60761x1_3 : Sum (page 60761) 32 64 (-27829) := join (a:=32) (n:=32) (m:=32) (z:=(-12279)) (w:=(-15550)) p60761x1_2 p60761x2_3
private theorem p60761x0_3 : Sum (page 60761) 0 96 (-12671) := join (a:=0) (n:=32) (m:=64) (z:=15158) (w:=(-27829)) p60761x0_1 p60761x1_3
private theorem r60761 : Mixed 60761 60762 := rect_one (certify (K:=167) (blocks:=96) (s:=(-20)) (t:=(-12671)) (by decide +kernel) s60761x0_1 p60761x0_3 (by decide +kernel))
private theorem g60761 : Mixed 60762 60763 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s60763x0_1 : Sum (candidate 60763) 1 167 (-13) := checked (by decide +kernel)
private theorem p60763x0_1 : Sum (page 60763) 0 32 15151 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60763x1_2 : Sum (page 60763) 32 32 (-12254) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60763x2_3 : Sum (page 60763) 64 32 (-15575) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60763x1_3 : Sum (page 60763) 32 64 (-27829) := join (a:=32) (n:=32) (m:=32) (z:=(-12254)) (w:=(-15575)) p60763x1_2 p60763x2_3
private theorem p60763x0_3 : Sum (page 60763) 0 96 (-12678) := join (a:=0) (n:=32) (m:=64) (z:=15151) (w:=(-27829)) p60763x0_1 p60763x1_3
private theorem r60763 : Mixed 60763 60764 := rect_one (certify (K:=167) (blocks:=96) (s:=(-13)) (t:=(-12678)) (by decide +kernel) s60763x0_1 p60763x0_3 (by decide +kernel))
private theorem g60763 : Mixed 60764 60773 := from_sparse (skip_interval (n:=9) (w:=0x4018088620038080604) (by decide +kernel))
private theorem s60773x0_1 : Sum (candidate 60773) 1 167 (-33) := checked (by decide +kernel)
private theorem p60773x0_1 : Sum (page 60773) 0 32 15139 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60773x1_2 : Sum (page 60773) 32 32 (-12217) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60773x2_3 : Sum (page 60773) 64 32 (-15580) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60773x1_3 : Sum (page 60773) 32 64 (-27797) := join (a:=32) (n:=32) (m:=32) (z:=(-12217)) (w:=(-15580)) p60773x1_2 p60773x2_3
private theorem p60773x0_3 : Sum (page 60773) 0 96 (-12658) := join (a:=0) (n:=32) (m:=64) (z:=15139) (w:=(-27797)) p60773x0_1 p60773x1_3
private theorem r60773 : Mixed 60773 60774 := rect_one (certify (K:=167) (blocks:=96) (s:=(-33)) (t:=(-12658)) (by decide +kernel) s60773x0_1 p60773x0_3 (by decide +kernel))
private theorem g60773 : Mixed 60774 60779 := from_sparse (skip_interval (n:=5) (w:=0x20d8203202) (by decide +kernel))
private theorem s60779x0_1 : Sum (candidate 60779) 1 167 (-79) := checked (by decide +kernel)
private theorem p60779x0_1 : Sum (page 60779) 0 32 15121 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60779x1_2 : Sum (page 60779) 32 32 (-12195) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60779x2_3 : Sum (page 60779) 64 32 (-15538) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60779x1_3 : Sum (page 60779) 32 64 (-27733) := join (a:=32) (n:=32) (m:=32) (z:=(-12195)) (w:=(-15538)) p60779x1_2 p60779x2_3
private theorem p60779x0_3 : Sum (page 60779) 0 96 (-12612) := join (a:=0) (n:=32) (m:=64) (z:=15121) (w:=(-27733)) p60779x0_1 p60779x1_3
private theorem r60779 : Mixed 60779 60780 := rect_one (certify (K:=167) (blocks:=96) (s:=(-79)) (t:=(-12612)) (by decide +kernel) s60779x0_1 p60779x0_3 (by decide +kernel))
private theorem g60779 : Mixed 60780 60793 := from_sparse (skip_interval (n:=13) (w:=0x80f80806042c8080a10018080e04) (by decide +kernel))
private theorem s60793x0_1 : Sum (candidate 60793) 1 167 (-135) := checked (by decide +kernel)
private theorem p60793x0_1 : Sum (page 60793) 0 32 15151 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60793x1_2 : Sum (page 60793) 32 32 (-12174) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60793x2_3 : Sum (page 60793) 64 32 (-15533) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60793x1_3 : Sum (page 60793) 32 64 (-27707) := join (a:=32) (n:=32) (m:=32) (z:=(-12174)) (w:=(-15533)) p60793x1_2 p60793x2_3
private theorem p60793x0_3 : Sum (page 60793) 0 96 (-12556) := join (a:=0) (n:=32) (m:=64) (z:=15151) (w:=(-27707)) p60793x0_1 p60793x1_3
private theorem r60793 : Mixed 60793 60794 := rect_one (certify (K:=167) (blocks:=96) (s:=(-135)) (t:=(-12556)) (by decide +kernel) s60793x0_1 p60793x0_3 (by decide +kernel))
private theorem g60793 : Mixed 60794 60811 := from_sparse (skip_interval (n:=17) (w:=0x218820060202810520201a014602058101202) (by decide +kernel))
private theorem s60811x0_1 : Sum (candidate 60811) 1 167 (-126) := checked (by decide +kernel)
private theorem p60811x0_1 : Sum (page 60811) 0 32 15147 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60811x1_2 : Sum (page 60811) 32 32 (-12148) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60811x2_3 : Sum (page 60811) 64 32 (-15564) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60811x1_3 : Sum (page 60811) 32 64 (-27712) := join (a:=32) (n:=32) (m:=32) (z:=(-12148)) (w:=(-15564)) p60811x1_2 p60811x2_3
private theorem p60811x0_3 : Sum (page 60811) 0 96 (-12565) := join (a:=0) (n:=32) (m:=64) (z:=15147) (w:=(-27712)) p60811x0_1 p60811x1_3
private theorem r60811 : Mixed 60811 60812 := rect_one (certify (K:=167) (blocks:=96) (s:=(-126)) (t:=(-12565)) (by decide +kernel) s60811x0_1 p60811x0_3 (by decide +kernel))
private theorem g60811 : Mixed 60812 60821 := from_sparse (skip_interval (n:=9) (w:=0x4018087a10028081204) (by decide +kernel))
private theorem s60821x0_1 : Sum (candidate 60821) 1 167 (-147) := checked (by decide +kernel)
private theorem p60821x0_1 : Sum (page 60821) 0 32 15210 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60821x1_2 : Sum (page 60821) 32 32 (-12182) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60821x2_3 : Sum (page 60821) 64 32 (-15572) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60821x1_3 : Sum (page 60821) 32 64 (-27754) := join (a:=32) (n:=32) (m:=32) (z:=(-12182)) (w:=(-15572)) p60821x1_2 p60821x2_3
private theorem p60821x0_3 : Sum (page 60821) 0 96 (-12544) := join (a:=0) (n:=32) (m:=64) (z:=15210) (w:=(-27754)) p60821x0_1 p60821x1_3
private theorem r60821 : Mixed 60821 60822 := rect_one (certify (K:=167) (blocks:=96) (s:=(-147)) (t:=(-12544)) (by decide +kernel) s60821x0_1 p60821x0_3 (by decide +kernel))
private theorem g60821 : Mixed 60822 60859 := from_sparse (skip_interval (n:=37) (w:=0x2098200602068100e02048408e0202810060205820a602018100a023f880a2021d8101a02018200e02) (by decide +kernel))
private theorem s60859x0_1 : Sum (candidate 60859) 1 168 (-166) := checked (by decide +kernel)
private theorem p60859x0_1 : Sum (page 60859) 0 32 15102 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60859x1_2 : Sum (page 60859) 32 32 (-12203) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60859x2_3 : Sum (page 60859) 64 31 (-18356) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60859x1_3 : Sum (page 60859) 32 63 (-30559) := join (a:=32) (n:=32) (m:=31) (z:=(-12203)) (w:=(-18356)) p60859x1_2 p60859x2_3
private theorem p60859x0_3 : Sum (page 60859) 0 95 (-15457) := join (a:=0) (n:=32) (m:=63) (z:=15102) (w:=(-30559)) p60859x0_1 p60859x1_3
private theorem r60859 : Mixed 60859 60860 := rect_one (certify (K:=168) (blocks:=95) (s:=(-166)) (t:=(-15457)) (by decide +kernel) s60859x0_1 p60859x0_3 (by decide +kernel))
private theorem g60859 : Mixed 60860 60869 := from_sparse (skip_interval (n:=9) (w:=0x4048080a403c8080604) (by decide +kernel))
private theorem s60869x0_1 : Sum (candidate 60869) 1 168 (-194) := checked (by decide +kernel)
private theorem p60869x0_1 : Sum (page 60869) 0 32 15133 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60869x1_2 : Sum (page 60869) 32 32 (-12194) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60869x2_3 : Sum (page 60869) 64 31 (-18368) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60869x1_3 : Sum (page 60869) 32 63 (-30562) := join (a:=32) (n:=32) (m:=31) (z:=(-12194)) (w:=(-18368)) p60869x1_2 p60869x2_3
private theorem p60869x0_3 : Sum (page 60869) 0 95 (-15429) := join (a:=0) (n:=32) (m:=63) (z:=15133) (w:=(-30562)) p60869x0_1 p60869x1_3
private theorem r60869 : Mixed 60869 60870 := rect_one (certify (K:=168) (blocks:=95) (s:=(-194)) (t:=(-15429)) (by decide +kernel) s60869x0_1 p60869x0_3 (by decide +kernel))
private theorem g60869 : Mixed 60870 60887 := from_sparse (skip_interval (n:=17) (w:=0x20d810d6020b840060208810fa02018203a02) (by decide +kernel))
private theorem s60887x0_1 : Sum (candidate 60887) 1 168 (-139) := checked (by decide +kernel)
private theorem p60887x0_1 : Sum (page 60887) 0 32 15153 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60887x1_2 : Sum (page 60887) 32 32 (-12209) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60887x2_3 : Sum (page 60887) 64 31 (-18428) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60887x1_3 : Sum (page 60887) 32 63 (-30637) := join (a:=32) (n:=32) (m:=31) (z:=(-12209)) (w:=(-18428)) p60887x1_2 p60887x2_3
private theorem p60887x0_3 : Sum (page 60887) 0 95 (-15484) := join (a:=0) (n:=32) (m:=63) (z:=15153) (w:=(-30637)) p60887x0_1 p60887x1_3
private theorem r60887 : Mixed 60887 60888 := rect_one (certify (K:=168) (blocks:=95) (s:=(-139)) (t:=(-15484)) (by decide +kernel) s60887x0_1 p60887x0_3 (by decide +kernel))
private theorem g60887 : Mixed 60888 60889 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s60889x0_1 : Sum (candidate 60889) 1 168 (-132) := checked (by decide +kernel)
private theorem p60889x0_1 : Sum (page 60889) 0 32 15137 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60889x1_2 : Sum (page 60889) 32 32 (-12199) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60889x2_3 : Sum (page 60889) 64 31 (-18429) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60889x1_3 : Sum (page 60889) 32 63 (-30628) := join (a:=32) (n:=32) (m:=31) (z:=(-12199)) (w:=(-18429)) p60889x1_2 p60889x2_3
private theorem p60889x0_3 : Sum (page 60889) 0 95 (-15491) := join (a:=0) (n:=32) (m:=63) (z:=15137) (w:=(-30628)) p60889x0_1 p60889x1_3
private theorem r60889 : Mixed 60889 60890 := rect_one (certify (K:=168) (blocks:=95) (s:=(-132)) (t:=(-15491)) (by decide +kernel) s60889x0_1 p60889x0_3 (by decide +kernel))
private theorem g60889 : Mixed 60890 60899 := from_sparse (skip_interval (n:=9) (w:=0x2018800a02038100602) (by decide +kernel))
private theorem s60899x0_1 : Sum (candidate 60899) 1 168 (-87) := checked (by decide +kernel)
private theorem p60899x0_1 : Sum (page 60899) 0 32 15120 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60899x1_2 : Sum (page 60899) 32 32 (-12225) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60899x2_3 : Sum (page 60899) 64 31 (-18431) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60899x1_3 : Sum (page 60899) 32 63 (-30656) := join (a:=32) (n:=32) (m:=31) (z:=(-12225)) (w:=(-18431)) p60899x1_2 p60899x2_3
private theorem p60899x0_3 : Sum (page 60899) 0 95 (-15536) := join (a:=0) (n:=32) (m:=63) (z:=15120) (w:=(-30656)) p60899x0_1 p60899x1_3
private theorem r60899 : Mixed 60899 60900 := rect_one (certify (K:=168) (blocks:=95) (s:=(-87)) (t:=(-15536)) (by decide +kernel) s60899x0_1 p60899x0_3 (by decide +kernel))
private theorem g60899 : Mixed 60900 60901 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s60901x0_1 : Sum (candidate 60901) 1 168 (-92) := checked (by decide +kernel)
private theorem p60901x0_1 : Sum (page 60901) 0 32 15122 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60901x1_2 : Sum (page 60901) 32 32 (-12219) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60901x2_3 : Sum (page 60901) 64 31 (-18434) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60901x1_3 : Sum (page 60901) 32 63 (-30653) := join (a:=32) (n:=32) (m:=31) (z:=(-12219)) (w:=(-18434)) p60901x1_2 p60901x2_3
private theorem p60901x0_3 : Sum (page 60901) 0 95 (-15531) := join (a:=0) (n:=32) (m:=63) (z:=15122) (w:=(-30653)) p60901x0_1 p60901x1_3
private theorem r60901 : Mixed 60901 60902 := rect_one (certify (K:=168) (blocks:=95) (s:=(-92)) (t:=(-15531)) (by decide +kernel) s60901x0_1 p60901x0_3 (by decide +kernel))
private theorem g60901 : Mixed 60902 60913 := from_sparse (skip_interval (n:=11) (w:=0x402202018106202028201202) (by decide +kernel))
private theorem s60913x0_1 : Sum (candidate 60913) 1 168 (-75) := checked (by decide +kernel)
private theorem p60913x0_1 : Sum (page 60913) 0 32 15096 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60913x1_2 : Sum (page 60913) 32 32 (-12234) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60913x2_3 : Sum (page 60913) 64 31 (-18410) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60913x1_3 : Sum (page 60913) 32 63 (-30644) := join (a:=32) (n:=32) (m:=31) (z:=(-12234)) (w:=(-18410)) p60913x1_2 p60913x2_3
private theorem p60913x0_3 : Sum (page 60913) 0 95 (-15548) := join (a:=0) (n:=32) (m:=63) (z:=15096) (w:=(-30644)) p60913x0_1 p60913x1_3
private theorem r60913 : Mixed 60913 60914 := rect_one (certify (K:=168) (blocks:=95) (s:=(-75)) (t:=(-15548)) (by decide +kernel) s60913x0_1 p60913x0_3 (by decide +kernel))
private theorem g60913 : Mixed 60914 60917 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s60917x0_1 : Sum (candidate 60917) 1 168 (-82) := checked (by decide +kernel)
private theorem p60917x0_1 : Sum (page 60917) 0 32 15100 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60917x1_2 : Sum (page 60917) 32 32 (-12250) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60917x2_3 : Sum (page 60917) 64 31 (-18391) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60917x1_3 : Sum (page 60917) 32 63 (-30641) := join (a:=32) (n:=32) (m:=31) (z:=(-12250)) (w:=(-18391)) p60917x1_2 p60917x2_3
private theorem p60917x0_3 : Sum (page 60917) 0 95 (-15541) := join (a:=0) (n:=32) (m:=63) (z:=15100) (w:=(-30641)) p60917x0_1 p60917x1_3
private theorem r60917 : Mixed 60917 60918 := rect_one (certify (K:=168) (blocks:=95) (s:=(-82)) (t:=(-15541)) (by decide +kernel) s60917x0_1 p60917x0_3 (by decide +kernel))
private theorem g60917 : Mixed 60918 60919 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s60919x0_1 : Sum (candidate 60919) 1 168 (-77) := checked (by decide +kernel)
private theorem p60919x0_1 : Sum (page 60919) 0 32 15083 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60919x1_2 : Sum (page 60919) 32 32 (-12240) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60919x2_3 : Sum (page 60919) 64 31 (-18389) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60919x1_3 : Sum (page 60919) 32 63 (-30629) := join (a:=32) (n:=32) (m:=31) (z:=(-12240)) (w:=(-18389)) p60919x1_2 p60919x2_3
private theorem p60919x0_3 : Sum (page 60919) 0 95 (-15546) := join (a:=0) (n:=32) (m:=63) (z:=15083) (w:=(-30629)) p60919x0_1 p60919x1_3
private theorem r60919 : Mixed 60919 60920 := rect_one (certify (K:=168) (blocks:=95) (s:=(-77)) (t:=(-15546)) (by decide +kernel) s60919x0_1 p60919x0_3 (by decide +kernel))
private theorem g60919 : Mixed 60920 60923 := from_sparse (skip_interval (n:=3) (w:=0x81208) (by decide +kernel))
private theorem s60923x0_1 : Sum (candidate 60923) 1 168 (-56) := checked (by decide +kernel)
private theorem p60923x0_1 : Sum (page 60923) 0 32 15116 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60923x1_2 : Sum (page 60923) 32 32 (-12293) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60923x2_3 : Sum (page 60923) 64 31 (-18390) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60923x1_3 : Sum (page 60923) 32 63 (-30683) := join (a:=32) (n:=32) (m:=31) (z:=(-12293)) (w:=(-18390)) p60923x1_2 p60923x2_3
private theorem p60923x0_3 : Sum (page 60923) 0 95 (-15567) := join (a:=0) (n:=32) (m:=63) (z:=15116) (w:=(-30683)) p60923x0_1 p60923x1_3
private theorem r60923 : Mixed 60923 60924 := rect_one (certify (K:=168) (blocks:=95) (s:=(-56)) (t:=(-15567)) (by decide +kernel) s60923x0_1 p60923x0_3 (by decide +kernel))
private theorem g60923 : Mixed 60924 60937 := from_sparse (skip_interval (n:=13) (w:=0x8028080604068081677018083204) (by decide +kernel))
private theorem s60937x0_1 : Sum (candidate 60937) 1 168 (-137) := checked (by decide +kernel)
private theorem p60937x0_1 : Sum (page 60937) 0 32 15092 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60937x1_2 : Sum (page 60937) 32 32 (-12202) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60937x2_3 : Sum (page 60937) 64 31 (-18376) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60937x1_3 : Sum (page 60937) 32 63 (-30578) := join (a:=32) (n:=32) (m:=31) (z:=(-12202)) (w:=(-18376)) p60937x1_2 p60937x2_3
private theorem p60937x0_3 : Sum (page 60937) 0 95 (-15486) := join (a:=0) (n:=32) (m:=63) (z:=15092) (w:=(-30578)) p60937x0_1 p60937x1_3
private theorem r60937 : Mixed 60937 60938 := rect_one (certify (K:=168) (blocks:=95) (s:=(-137)) (t:=(-15486)) (by decide +kernel) s60937x0_1 p60937x0_3 (by decide +kernel))
private theorem g60937 : Mixed 60938 60943 := from_sparse (skip_interval (n:=5) (w:=0x24a8103602) (by decide +kernel))
private theorem s60943x0_1 : Sum (candidate 60943) 1 168 (-167) := checked (by decide +kernel)
private theorem p60943x0_1 : Sum (page 60943) 0 32 15095 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60943x1_2 : Sum (page 60943) 32 32 (-12200) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60943x2_3 : Sum (page 60943) 64 31 (-18351) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60943x1_3 : Sum (page 60943) 32 63 (-30551) := join (a:=32) (n:=32) (m:=31) (z:=(-12200)) (w:=(-18351)) p60943x1_2 p60943x2_3
private theorem p60943x0_3 : Sum (page 60943) 0 95 (-15456) := join (a:=0) (n:=32) (m:=63) (z:=15095) (w:=(-30551)) p60943x0_1 p60943x1_3
private theorem r60943 : Mixed 60943 60944 := rect_one (certify (K:=168) (blocks:=95) (s:=(-167)) (t:=(-15456)) (by decide +kernel) s60943x0_1 p60943x0_3 (by decide +kernel))
private theorem g60943 : Mixed 60944 60953 := from_sparse (skip_interval (n:=9) (w:=0x8018080e041d8080610) (by decide +kernel))
private theorem s60953x0_1 : Sum (candidate 60953) 1 168 (-140) := checked (by decide +kernel)
private theorem p60953x0_1 : Sum (page 60953) 0 32 15096 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60953x1_2 : Sum (page 60953) 32 32 (-12208) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60953x2_3 : Sum (page 60953) 64 31 (-18371) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60953x1_3 : Sum (page 60953) 32 63 (-30579) := join (a:=32) (n:=32) (m:=31) (z:=(-12208)) (w:=(-18371)) p60953x1_2 p60953x2_3
private theorem p60953x0_3 : Sum (page 60953) 0 95 (-15483) := join (a:=0) (n:=32) (m:=63) (z:=15096) (w:=(-30579)) p60953x0_1 p60953x1_3
private theorem r60953 : Mixed 60953 60954 := rect_one (certify (K:=168) (blocks:=95) (s:=(-140)) (t:=(-15483)) (by decide +kernel) s60953x0_1 p60953x0_3 (by decide +kernel))
private theorem g60953 : Mixed 60954 60961 := from_sparse (skip_interval (n:=7) (w:=0x805e02048100a02) (by decide +kernel))
private theorem s60961x0_1 : Sum (candidate 60961) 1 168 (-157) := checked (by decide +kernel)
private theorem p60961x0_1 : Sum (page 60961) 0 32 15060 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60961x1_2 : Sum (page 60961) 32 32 (-12107) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60961x2_3 : Sum (page 60961) 64 31 (-18419) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60961x1_3 : Sum (page 60961) 32 63 (-30526) := join (a:=32) (n:=32) (m:=31) (z:=(-12107)) (w:=(-18419)) p60961x1_2 p60961x2_3
private theorem p60961x0_3 : Sum (page 60961) 0 95 (-15466) := join (a:=0) (n:=32) (m:=63) (z:=15060) (w:=(-30526)) p60961x0_1 p60961x1_3
private theorem r60961 : Mixed 60961 60962 := rect_one (certify (K:=168) (blocks:=95) (s:=(-157)) (t:=(-15466)) (by decide +kernel) s60961x0_1 p60961x0_3 (by decide +kernel))
private theorem g60961 : Mixed 60962 61001 := from_sparse (skip_interval (n:=39) (w:=0x2006025a8100a02799000e02238100602028201a0201811a602038401202058102602018205202028100602) (by decide +kernel))
private theorem s61001x0_1 : Sum (candidate 61001) 1 168 (-283) := checked (by decide +kernel)
private theorem p61001x0_1 : Sum (page 61001) 0 32 15112 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61001x1_2 : Sum (page 61001) 32 32 (-12123) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61001x2_3 : Sum (page 61001) 64 31 (-18329) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61001x1_3 : Sum (page 61001) 32 63 (-30452) := join (a:=32) (n:=32) (m:=31) (z:=(-12123)) (w:=(-18329)) p61001x1_2 p61001x2_3
private theorem p61001x0_3 : Sum (page 61001) 0 95 (-15340) := join (a:=0) (n:=32) (m:=63) (z:=15112) (w:=(-30452)) p61001x0_1 p61001x1_3
private theorem r61001 : Mixed 61001 61002 := rect_one (certify (K:=168) (blocks:=95) (s:=(-283)) (t:=(-15340)) (by decide +kernel) s61001x0_1 p61001x0_3 (by decide +kernel))
private theorem g61001 : Mixed 61002 61007 := from_sparse (skip_interval (n:=5) (w:=0x2018106a02) (by decide +kernel))
private theorem s61007x0_1 : Sum (candidate 61007) 1 168 (-253) := checked (by decide +kernel)
private theorem p61007x0_1 : Sum (page 61007) 0 32 15103 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61007x1_2 : Sum (page 61007) 32 32 (-12134) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61007x2_3 : Sum (page 61007) 64 31 (-18339) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61007x1_3 : Sum (page 61007) 32 63 (-30473) := join (a:=32) (n:=32) (m:=31) (z:=(-12134)) (w:=(-18339)) p61007x1_2 p61007x2_3
private theorem p61007x0_3 : Sum (page 61007) 0 95 (-15370) := join (a:=0) (n:=32) (m:=63) (z:=15103) (w:=(-30473)) p61007x0_1 p61007x1_3
private theorem r61007 : Mixed 61007 61008 := rect_one (certify (K:=168) (blocks:=95) (s:=(-253)) (t:=(-15370)) (by decide +kernel) s61007x0_1 p61007x0_3 (by decide +kernel))
private theorem g61007 : Mixed 61008 61027 := from_sparse (skip_interval (n:=19) (w:=0x83220018091604038080608028082204048095210) (by decide +kernel))
private theorem s61027x0_1 : Sum (candidate 61027) 1 168 (-216) := checked (by decide +kernel)
private theorem p61027x0_1 : Sum (page 61027) 0 32 15061 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61027x1_2 : Sum (page 61027) 32 32 (-12121) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61027x2_3 : Sum (page 61027) 64 31 (-18347) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61027x1_3 : Sum (page 61027) 32 63 (-30468) := join (a:=32) (n:=32) (m:=31) (z:=(-12121)) (w:=(-18347)) p61027x1_2 p61027x2_3
private theorem p61027x0_3 : Sum (page 61027) 0 95 (-15407) := join (a:=0) (n:=32) (m:=63) (z:=15061) (w:=(-30468)) p61027x0_1 p61027x1_3
private theorem r61027 : Mixed 61027 61028 := rect_one (certify (K:=168) (blocks:=95) (s:=(-216)) (t:=(-15407)) (by decide +kernel) s61027x0_1 p61027x0_3 (by decide +kernel))
private theorem g61027 : Mixed 61028 61031 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s61031x0_1 : Sum (candidate 61031) 1 168 (-212) := checked (by decide +kernel)
private theorem p61031x0_1 : Sum (page 61031) 0 32 15064 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61031x1_2 : Sum (page 61031) 32 32 (-12115) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61031x2_3 : Sum (page 61031) 64 31 (-18360) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61031x1_3 : Sum (page 61031) 32 63 (-30475) := join (a:=32) (n:=32) (m:=31) (z:=(-12115)) (w:=(-18360)) p61031x1_2 p61031x2_3
private theorem p61031x0_3 : Sum (page 61031) 0 95 (-15411) := join (a:=0) (n:=32) (m:=63) (z:=15064) (w:=(-30475)) p61031x0_1 p61031x1_3
private theorem r61031 : Mixed 61031 61032 := rect_one (certify (K:=168) (blocks:=95) (s:=(-212)) (t:=(-15411)) (by decide +kernel) s61031x0_1 p61031x0_3 (by decide +kernel))
private theorem g61031 : Mixed 61032 61043 := from_sparse (skip_interval (n:=11) (w:=0x80610058088604018080e08) (by decide +kernel))
private theorem h0_1 : Mixed 60521 60522 := r60521
private theorem h1_2 : Mixed 60522 60527 := g60521
private theorem h2_3 : Mixed 60527 60528 := r60527
private theorem h1_3 : Mixed 60522 60528 := mixed_join (b:=60527) h1_2 h2_3
private theorem h0_3 : Mixed 60521 60528 := mixed_join (b:=60522) h0_1 h1_3
private theorem h3_4 : Mixed 60528 60539 := g60527
private theorem h4_5 : Mixed 60539 60540 := r60539
private theorem h5_6 : Mixed 60540 60589 := g60539
private theorem h4_6 : Mixed 60539 60589 := mixed_join (b:=60540) h4_5 h5_6
private theorem h3_6 : Mixed 60528 60589 := mixed_join (b:=60539) h3_4 h4_6
private theorem h0_6 : Mixed 60521 60589 := mixed_join (b:=60528) h0_3 h3_6
private theorem h6_7 : Mixed 60589 60590 := r60589
private theorem h7_8 : Mixed 60590 60601 := g60589
private theorem h8_9 : Mixed 60601 60602 := r60601
private theorem h7_9 : Mixed 60590 60602 := mixed_join (b:=60601) h7_8 h8_9
private theorem h6_9 : Mixed 60589 60602 := mixed_join (b:=60590) h6_7 h7_9
private theorem h9_10 : Mixed 60602 60607 := g60601
private theorem h10_11 : Mixed 60607 60608 := r60607
private theorem h11_12 : Mixed 60608 60611 := g60607
private theorem h10_12 : Mixed 60607 60611 := mixed_join (b:=60608) h10_11 h11_12
private theorem h9_12 : Mixed 60602 60611 := mixed_join (b:=60607) h9_10 h10_12
private theorem h6_12 : Mixed 60589 60611 := mixed_join (b:=60602) h6_9 h9_12
private theorem h0_12 : Mixed 60521 60611 := mixed_join (b:=60589) h0_6 h6_12
private theorem h12_13 : Mixed 60611 60612 := r60611
private theorem h13_14 : Mixed 60612 60617 := g60611
private theorem h14_15 : Mixed 60617 60618 := r60617
private theorem h13_15 : Mixed 60612 60618 := mixed_join (b:=60617) h13_14 h14_15
private theorem h12_15 : Mixed 60611 60618 := mixed_join (b:=60612) h12_13 h13_15
private theorem h15_16 : Mixed 60618 60623 := g60617
private theorem h16_17 : Mixed 60623 60624 := r60623
private theorem h17_18 : Mixed 60624 60631 := g60623
private theorem h16_18 : Mixed 60623 60631 := mixed_join (b:=60624) h16_17 h17_18
private theorem h15_18 : Mixed 60618 60631 := mixed_join (b:=60623) h15_16 h16_18
private theorem h12_18 : Mixed 60611 60631 := mixed_join (b:=60618) h12_15 h15_18
private theorem h18_19 : Mixed 60631 60632 := r60631
private theorem h19_20 : Mixed 60632 60637 := g60631
private theorem h20_21 : Mixed 60637 60638 := r60637
private theorem h19_21 : Mixed 60632 60638 := mixed_join (b:=60637) h19_20 h20_21
private theorem h18_21 : Mixed 60631 60638 := mixed_join (b:=60632) h18_19 h19_21
private theorem h21_22 : Mixed 60638 60647 := g60637
private theorem h22_23 : Mixed 60647 60648 := r60647
private theorem h23_24 : Mixed 60648 60649 := g60647
private theorem h22_24 : Mixed 60647 60649 := mixed_join (b:=60648) h22_23 h23_24
private theorem h21_24 : Mixed 60638 60649 := mixed_join (b:=60647) h21_22 h22_24
private theorem h18_24 : Mixed 60631 60649 := mixed_join (b:=60638) h18_21 h21_24
private theorem h12_24 : Mixed 60611 60649 := mixed_join (b:=60631) h12_18 h18_24
private theorem h0_24 : Mixed 60521 60649 := mixed_join (b:=60611) h0_12 h12_24
private theorem h24_25 : Mixed 60649 60650 := r60649
private theorem h25_26 : Mixed 60650 60659 := g60649
private theorem h26_27 : Mixed 60659 60660 := r60659
private theorem h25_27 : Mixed 60650 60660 := mixed_join (b:=60659) h25_26 h26_27
private theorem h24_27 : Mixed 60649 60660 := mixed_join (b:=60650) h24_25 h25_27
private theorem h27_28 : Mixed 60660 60661 := g60659
private theorem h28_29 : Mixed 60661 60662 := r60661
private theorem h29_30 : Mixed 60662 60679 := g60661
private theorem h28_30 : Mixed 60661 60679 := mixed_join (b:=60662) h28_29 h29_30
private theorem h27_30 : Mixed 60660 60679 := mixed_join (b:=60661) h27_28 h28_30
private theorem h24_30 : Mixed 60649 60679 := mixed_join (b:=60660) h24_27 h27_30
private theorem h30_31 : Mixed 60679 60680 := r60679
private theorem h31_32 : Mixed 60680 60689 := g60679
private theorem h32_33 : Mixed 60689 60690 := r60689
private theorem h31_33 : Mixed 60680 60690 := mixed_join (b:=60689) h31_32 h32_33
private theorem h30_33 : Mixed 60679 60690 := mixed_join (b:=60680) h30_31 h31_33
private theorem h33_34 : Mixed 60690 60703 := g60689
private theorem h34_35 : Mixed 60703 60704 := r60703
private theorem h35_36 : Mixed 60704 60719 := g60703
private theorem h34_36 : Mixed 60703 60719 := mixed_join (b:=60704) h34_35 h35_36
private theorem h33_36 : Mixed 60690 60719 := mixed_join (b:=60703) h33_34 h34_36
private theorem h30_36 : Mixed 60679 60719 := mixed_join (b:=60690) h30_33 h33_36
private theorem h24_36 : Mixed 60649 60719 := mixed_join (b:=60679) h24_30 h30_36
private theorem h36_37 : Mixed 60719 60720 := r60719
private theorem h37_38 : Mixed 60720 60727 := g60719
private theorem h38_39 : Mixed 60727 60728 := r60727
private theorem h37_39 : Mixed 60720 60728 := mixed_join (b:=60727) h37_38 h38_39
private theorem h36_39 : Mixed 60719 60728 := mixed_join (b:=60720) h36_37 h37_39
private theorem h39_40 : Mixed 60728 60733 := g60727
private theorem h40_41 : Mixed 60733 60734 := r60733
private theorem h41_42 : Mixed 60734 60737 := g60733
private theorem h40_42 : Mixed 60733 60737 := mixed_join (b:=60734) h40_41 h41_42
private theorem h39_42 : Mixed 60728 60737 := mixed_join (b:=60733) h39_40 h40_42
private theorem h36_42 : Mixed 60719 60737 := mixed_join (b:=60728) h36_39 h39_42
private theorem h42_43 : Mixed 60737 60738 := r60737
private theorem h43_44 : Mixed 60738 60757 := g60737
private theorem h44_45 : Mixed 60757 60758 := r60757
private theorem h43_45 : Mixed 60738 60758 := mixed_join (b:=60757) h43_44 h44_45
private theorem h42_45 : Mixed 60737 60758 := mixed_join (b:=60738) h42_43 h43_45
private theorem h45_46 : Mixed 60758 60761 := g60757
private theorem h46_47 : Mixed 60761 60762 := r60761
private theorem h47_48 : Mixed 60762 60763 := g60761
private theorem h46_48 : Mixed 60761 60763 := mixed_join (b:=60762) h46_47 h47_48
private theorem h45_48 : Mixed 60758 60763 := mixed_join (b:=60761) h45_46 h46_48
private theorem h42_48 : Mixed 60737 60763 := mixed_join (b:=60758) h42_45 h45_48
private theorem h36_48 : Mixed 60719 60763 := mixed_join (b:=60737) h36_42 h42_48
private theorem h24_48 : Mixed 60649 60763 := mixed_join (b:=60719) h24_36 h36_48
private theorem h0_48 : Mixed 60521 60763 := mixed_join (b:=60649) h0_24 h24_48
private theorem h48_49 : Mixed 60763 60764 := r60763
private theorem h49_50 : Mixed 60764 60773 := g60763
private theorem h50_51 : Mixed 60773 60774 := r60773
private theorem h49_51 : Mixed 60764 60774 := mixed_join (b:=60773) h49_50 h50_51
private theorem h48_51 : Mixed 60763 60774 := mixed_join (b:=60764) h48_49 h49_51
private theorem h51_52 : Mixed 60774 60779 := g60773
private theorem h52_53 : Mixed 60779 60780 := r60779
private theorem h53_54 : Mixed 60780 60793 := g60779
private theorem h52_54 : Mixed 60779 60793 := mixed_join (b:=60780) h52_53 h53_54
private theorem h51_54 : Mixed 60774 60793 := mixed_join (b:=60779) h51_52 h52_54
private theorem h48_54 : Mixed 60763 60793 := mixed_join (b:=60774) h48_51 h51_54
private theorem h54_55 : Mixed 60793 60794 := r60793
private theorem h55_56 : Mixed 60794 60811 := g60793
private theorem h56_57 : Mixed 60811 60812 := r60811
private theorem h55_57 : Mixed 60794 60812 := mixed_join (b:=60811) h55_56 h56_57
private theorem h54_57 : Mixed 60793 60812 := mixed_join (b:=60794) h54_55 h55_57
private theorem h57_58 : Mixed 60812 60821 := g60811
private theorem h58_59 : Mixed 60821 60822 := r60821
private theorem h59_60 : Mixed 60822 60859 := g60821
private theorem h58_60 : Mixed 60821 60859 := mixed_join (b:=60822) h58_59 h59_60
private theorem h57_60 : Mixed 60812 60859 := mixed_join (b:=60821) h57_58 h58_60
private theorem h54_60 : Mixed 60793 60859 := mixed_join (b:=60812) h54_57 h57_60
private theorem h48_60 : Mixed 60763 60859 := mixed_join (b:=60793) h48_54 h54_60
private theorem h60_61 : Mixed 60859 60860 := r60859
private theorem h61_62 : Mixed 60860 60869 := g60859
private theorem h62_63 : Mixed 60869 60870 := r60869
private theorem h61_63 : Mixed 60860 60870 := mixed_join (b:=60869) h61_62 h62_63
private theorem h60_63 : Mixed 60859 60870 := mixed_join (b:=60860) h60_61 h61_63
private theorem h63_64 : Mixed 60870 60887 := g60869
private theorem h64_65 : Mixed 60887 60888 := r60887
private theorem h65_66 : Mixed 60888 60889 := g60887
private theorem h64_66 : Mixed 60887 60889 := mixed_join (b:=60888) h64_65 h65_66
private theorem h63_66 : Mixed 60870 60889 := mixed_join (b:=60887) h63_64 h64_66
private theorem h60_66 : Mixed 60859 60889 := mixed_join (b:=60870) h60_63 h63_66
private theorem h66_67 : Mixed 60889 60890 := r60889
private theorem h67_68 : Mixed 60890 60899 := g60889
private theorem h68_69 : Mixed 60899 60900 := r60899
private theorem h67_69 : Mixed 60890 60900 := mixed_join (b:=60899) h67_68 h68_69
private theorem h66_69 : Mixed 60889 60900 := mixed_join (b:=60890) h66_67 h67_69
private theorem h69_70 : Mixed 60900 60901 := g60899
private theorem h70_71 : Mixed 60901 60902 := r60901
private theorem h71_72 : Mixed 60902 60913 := g60901
private theorem h70_72 : Mixed 60901 60913 := mixed_join (b:=60902) h70_71 h71_72
private theorem h69_72 : Mixed 60900 60913 := mixed_join (b:=60901) h69_70 h70_72
private theorem h66_72 : Mixed 60889 60913 := mixed_join (b:=60900) h66_69 h69_72
private theorem h60_72 : Mixed 60859 60913 := mixed_join (b:=60889) h60_66 h66_72
private theorem h48_72 : Mixed 60763 60913 := mixed_join (b:=60859) h48_60 h60_72
private theorem h72_73 : Mixed 60913 60914 := r60913
private theorem h73_74 : Mixed 60914 60917 := g60913
private theorem h74_75 : Mixed 60917 60918 := r60917
private theorem h73_75 : Mixed 60914 60918 := mixed_join (b:=60917) h73_74 h74_75
private theorem h72_75 : Mixed 60913 60918 := mixed_join (b:=60914) h72_73 h73_75
private theorem h75_76 : Mixed 60918 60919 := g60917
private theorem h76_77 : Mixed 60919 60920 := r60919
private theorem h77_78 : Mixed 60920 60923 := g60919
private theorem h76_78 : Mixed 60919 60923 := mixed_join (b:=60920) h76_77 h77_78
private theorem h75_78 : Mixed 60918 60923 := mixed_join (b:=60919) h75_76 h76_78
private theorem h72_78 : Mixed 60913 60923 := mixed_join (b:=60918) h72_75 h75_78
private theorem h78_79 : Mixed 60923 60924 := r60923
private theorem h79_80 : Mixed 60924 60937 := g60923
private theorem h80_81 : Mixed 60937 60938 := r60937
private theorem h79_81 : Mixed 60924 60938 := mixed_join (b:=60937) h79_80 h80_81
private theorem h78_81 : Mixed 60923 60938 := mixed_join (b:=60924) h78_79 h79_81
private theorem h81_82 : Mixed 60938 60943 := g60937
private theorem h82_83 : Mixed 60943 60944 := r60943
private theorem h83_84 : Mixed 60944 60953 := g60943
private theorem h82_84 : Mixed 60943 60953 := mixed_join (b:=60944) h82_83 h83_84
private theorem h81_84 : Mixed 60938 60953 := mixed_join (b:=60943) h81_82 h82_84
private theorem h78_84 : Mixed 60923 60953 := mixed_join (b:=60938) h78_81 h81_84
private theorem h72_84 : Mixed 60913 60953 := mixed_join (b:=60923) h72_78 h78_84
private theorem h84_85 : Mixed 60953 60954 := r60953
private theorem h85_86 : Mixed 60954 60961 := g60953
private theorem h86_87 : Mixed 60961 60962 := r60961
private theorem h85_87 : Mixed 60954 60962 := mixed_join (b:=60961) h85_86 h86_87
private theorem h84_87 : Mixed 60953 60962 := mixed_join (b:=60954) h84_85 h85_87
private theorem h87_88 : Mixed 60962 61001 := g60961
private theorem h88_89 : Mixed 61001 61002 := r61001
private theorem h89_90 : Mixed 61002 61007 := g61001
private theorem h88_90 : Mixed 61001 61007 := mixed_join (b:=61002) h88_89 h89_90
private theorem h87_90 : Mixed 60962 61007 := mixed_join (b:=61001) h87_88 h88_90
private theorem h84_90 : Mixed 60953 61007 := mixed_join (b:=60962) h84_87 h87_90
private theorem h90_91 : Mixed 61007 61008 := r61007
private theorem h91_92 : Mixed 61008 61027 := g61007
private theorem h92_93 : Mixed 61027 61028 := r61027
private theorem h91_93 : Mixed 61008 61028 := mixed_join (b:=61027) h91_92 h92_93
private theorem h90_93 : Mixed 61007 61028 := mixed_join (b:=61008) h90_91 h91_93
private theorem h93_94 : Mixed 61028 61031 := g61027
private theorem h94_95 : Mixed 61031 61032 := r61031
private theorem h95_96 : Mixed 61032 61043 := g61031
private theorem h94_96 : Mixed 61031 61043 := mixed_join (b:=61032) h94_95 h95_96
private theorem h93_96 : Mixed 61028 61043 := mixed_join (b:=61031) h93_94 h94_96
private theorem h90_96 : Mixed 61007 61043 := mixed_join (b:=61028) h90_93 h93_96
private theorem h84_96 : Mixed 60953 61043 := mixed_join (b:=61007) h84_90 h90_96
private theorem h72_96 : Mixed 60913 61043 := mixed_join (b:=60953) h72_84 h84_96
private theorem h48_96 : Mixed 60763 61043 := mixed_join (b:=60913) h48_72 h72_96
private theorem h0_96 : Mixed 60521 61043 := mixed_join (b:=60763) h0_48 h48_96
public theorem rows : Mixed 60521 61043 := h0_96
end ButheNumeric.Rect.RectGroup129
