module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup132
private theorem s62137x0_1 : Sum (candidate 62137) 1 165 (-195) := checked (by decide +kernel)
private theorem p62137x0_1 : Sum (page 62137) 0 32 14812 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62137x1_2 : Sum (page 62137) 32 32 (-11952) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62137x2_3 : Sum (page 62137) 64 31 (-18009) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62137x1_3 : Sum (page 62137) 32 63 (-29961) := join (a:=32) (n:=32) (m:=31) (z:=(-11952)) (w:=(-18009)) p62137x1_2 p62137x2_3
private theorem p62137x0_3 : Sum (page 62137) 0 95 (-15149) := join (a:=0) (n:=32) (m:=63) (z:=14812) (w:=(-29961)) p62137x0_1 p62137x1_3
private theorem r62137 : Mixed 62137 62138 := rect_one (certify (K:=165) (blocks:=95) (s:=(-195)) (t:=(-15149)) (by decide +kernel) s62137x0_1 p62137x0_3 (by decide +kernel))
private theorem g62137 : Mixed 62138 62141 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s62141x0_1 : Sum (candidate 62141) 1 165 (-203) := checked (by decide +kernel)
private theorem p62141x0_1 : Sum (page 62141) 0 32 14793 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62141x1_2 : Sum (page 62141) 32 32 (-11924) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62141x2_3 : Sum (page 62141) 64 31 (-18010) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62141x1_3 : Sum (page 62141) 32 63 (-29934) := join (a:=32) (n:=32) (m:=31) (z:=(-11924)) (w:=(-18010)) p62141x1_2 p62141x2_3
private theorem p62141x0_3 : Sum (page 62141) 0 95 (-15141) := join (a:=0) (n:=32) (m:=63) (z:=14793) (w:=(-29934)) p62141x0_1 p62141x1_3
private theorem r62141 : Mixed 62141 62142 := rect_one (certify (K:=165) (blocks:=95) (s:=(-203)) (t:=(-15141)) (by decide +kernel) s62141x0_1 p62141x0_3 (by decide +kernel))
private theorem g62141 : Mixed 62142 62143 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s62143x0_1 : Sum (candidate 62143) 1 165 (-199) := checked (by decide +kernel)
private theorem p62143x0_1 : Sum (page 62143) 0 32 14815 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62143x1_2 : Sum (page 62143) 32 32 (-11938) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62143x2_3 : Sum (page 62143) 64 31 (-18022) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62143x1_3 : Sum (page 62143) 32 63 (-29960) := join (a:=32) (n:=32) (m:=31) (z:=(-11938)) (w:=(-18022)) p62143x1_2 p62143x2_3
private theorem p62143x0_3 : Sum (page 62143) 0 95 (-15145) := join (a:=0) (n:=32) (m:=63) (z:=14815) (w:=(-29960)) p62143x0_1 p62143x1_3
private theorem r62143 : Mixed 62143 62144 := rect_one (certify (K:=165) (blocks:=95) (s:=(-199)) (t:=(-15145)) (by decide +kernel) s62143x0_1 p62143x0_3 (by decide +kernel))
private theorem g62143 : Mixed 62144 62171 := from_sparse (skip_interval (n:=27) (w:=0x80608038080a040480816101e8080604028080e080180826040e8081240) (by decide +kernel))
private theorem s62171x0_1 : Sum (candidate 62171) 1 167 (-464) := checked (by decide +kernel)
private theorem p62171x0_1 : Sum (page 62171) 0 32 14784 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62171x1_2 : Sum (page 62171) 32 32 (-11920) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62171x2_3 : Sum (page 62171) 64 30 (-21771) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62171x1_3 : Sum (page 62171) 32 62 (-33691) := join (a:=32) (n:=32) (m:=30) (z:=(-11920)) (w:=(-21771)) p62171x1_2 p62171x2_3
private theorem p62171x0_3 : Sum (page 62171) 0 94 (-18907) := join (a:=0) (n:=32) (m:=62) (z:=14784) (w:=(-33691)) p62171x0_1 p62171x1_3
private theorem r62171 : Mixed 62171 62172 := rect_one (certify (K:=167) (blocks:=94) (s:=(-464)) (t:=(-18907)) (by decide +kernel) s62171x0_1 p62171x0_3 (by decide +kernel))
private theorem g62171 : Mixed 62172 62189 := from_sparse (skip_interval (n:=17) (w:=0x4018080a0805808360406808c220018089e04) (by decide +kernel))
private theorem s62189x0_1 : Sum (candidate 62189) 1 167 (-439) := checked (by decide +kernel)
private theorem p62189x0_1 : Sum (page 62189) 0 32 14799 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62189x1_2 : Sum (page 62189) 32 32 (-11937) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62189x2_3 : Sum (page 62189) 64 30 (-21794) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62189x1_3 : Sum (page 62189) 32 62 (-33731) := join (a:=32) (n:=32) (m:=30) (z:=(-11937)) (w:=(-21794)) p62189x1_2 p62189x2_3
private theorem p62189x0_3 : Sum (page 62189) 0 94 (-18932) := join (a:=0) (n:=32) (m:=62) (z:=14799) (w:=(-33731)) p62189x0_1 p62189x1_3
private theorem r62189 : Mixed 62189 62190 := rect_one (certify (K:=167) (blocks:=94) (s:=(-439)) (t:=(-18932)) (by decide +kernel) s62189x0_1 p62189x0_3 (by decide +kernel))
private theorem g62189 : Mixed 62190 62191 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s62191x0_1 : Sum (candidate 62191) 1 167 (-462) := checked (by decide +kernel)
private theorem p62191x0_1 : Sum (page 62191) 0 32 14798 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62191x1_2 : Sum (page 62191) 32 32 (-11911) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62191x2_3 : Sum (page 62191) 64 30 (-21796) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62191x1_3 : Sum (page 62191) 32 62 (-33707) := join (a:=32) (n:=32) (m:=30) (z:=(-11911)) (w:=(-21796)) p62191x1_2 p62191x2_3
private theorem p62191x0_3 : Sum (page 62191) 0 94 (-18909) := join (a:=0) (n:=32) (m:=62) (z:=14798) (w:=(-33707)) p62191x0_1 p62191x1_3
private theorem r62191 : Mixed 62191 62192 := rect_one (certify (K:=167) (blocks:=94) (s:=(-462)) (t:=(-18909)) (by decide +kernel) s62191x0_1 p62191x0_3 (by decide +kernel))
private theorem g62191 : Mixed 62192 62201 := from_sparse (skip_interval (n:=9) (w:=0x8048084a04028080610) (by decide +kernel))
private theorem s62201x0_1 : Sum (candidate 62201) 1 167 (-490) := checked (by decide +kernel)
private theorem p62201x0_1 : Sum (page 62201) 0 32 14797 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62201x1_2 : Sum (page 62201) 32 32 (-11882) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62201x2_3 : Sum (page 62201) 64 30 (-21796) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62201x1_3 : Sum (page 62201) 32 62 (-33678) := join (a:=32) (n:=32) (m:=30) (z:=(-11882)) (w:=(-21796)) p62201x1_2 p62201x2_3
private theorem p62201x0_3 : Sum (page 62201) 0 94 (-18881) := join (a:=0) (n:=32) (m:=62) (z:=14797) (w:=(-33678)) p62201x0_1 p62201x1_3
private theorem r62201 : Mixed 62201 62202 := rect_one (certify (K:=167) (blocks:=94) (s:=(-490)) (t:=(-18881)) (by decide +kernel) s62201x0_1 p62201x0_3 (by decide +kernel))
private theorem g62201 : Mixed 62202 62207 := from_sparse (skip_interval (n:=5) (w:=0x2018102202) (by decide +kernel))
private theorem s62207x0_1 : Sum (candidate 62207) 1 167 (-473) := checked (by decide +kernel)
private theorem p62207x0_1 : Sum (page 62207) 0 32 14772 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62207x1_2 : Sum (page 62207) 32 32 (-11865) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62207x2_3 : Sum (page 62207) 64 30 (-21805) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62207x1_3 : Sum (page 62207) 32 62 (-33670) := join (a:=32) (n:=32) (m:=30) (z:=(-11865)) (w:=(-21805)) p62207x1_2 p62207x2_3
private theorem p62207x0_3 : Sum (page 62207) 0 94 (-18898) := join (a:=0) (n:=32) (m:=62) (z:=14772) (w:=(-33670)) p62207x0_1 p62207x1_3
private theorem r62207 : Mixed 62207 62208 := rect_one (certify (K:=167) (blocks:=94) (s:=(-473)) (t:=(-18898)) (by decide +kernel) s62207x0_1 p62207x0_3 (by decide +kernel))
private theorem g62207 : Mixed 62208 62213 := from_sparse (skip_interval (n:=5) (w:=0x4018080ef3) (by decide +kernel))
private theorem s62213x0_1 : Sum (candidate 62213) 1 166 (-368) := checked (by decide +kernel)
private theorem p62213x0_1 : Sum (page 62213) 0 32 14790 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62213x1_2 : Sum (page 62213) 32 32 (-11865) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62213x2_3 : Sum (page 62213) 64 30 (-21812) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62213x1_3 : Sum (page 62213) 32 62 (-33677) := join (a:=32) (n:=32) (m:=30) (z:=(-11865)) (w:=(-21812)) p62213x1_2 p62213x2_3
private theorem p62213x0_3 : Sum (page 62213) 0 94 (-18887) := join (a:=0) (n:=32) (m:=62) (z:=14790) (w:=(-33677)) p62213x0_1 p62213x1_3
private theorem r62213 : Mixed 62213 62214 := rect_one (certify (K:=166) (blocks:=94) (s:=(-368)) (t:=(-18887)) (by decide +kernel) s62213x0_1 p62213x0_3 (by decide +kernel))
private theorem g62213 : Mixed 62214 62219 := from_sparse (skip_interval (n:=5) (w:=0x2048200a02) (by decide +kernel))
private theorem s62219x0_1 : Sum (candidate 62219) 1 166 (-357) := checked (by decide +kernel)
private theorem p62219x0_1 : Sum (page 62219) 0 32 14801 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62219x1_2 : Sum (page 62219) 32 32 (-11864) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62219x2_3 : Sum (page 62219) 64 30 (-21835) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62219x1_3 : Sum (page 62219) 32 62 (-33699) := join (a:=32) (n:=32) (m:=30) (z:=(-11864)) (w:=(-21835)) p62219x1_2 p62219x2_3
private theorem p62219x0_3 : Sum (page 62219) 0 94 (-18898) := join (a:=0) (n:=32) (m:=62) (z:=14801) (w:=(-33699)) p62219x0_1 p62219x1_3
private theorem r62219 : Mixed 62219 62220 := rect_one (certify (K:=166) (blocks:=94) (s:=(-357)) (t:=(-18898)) (by decide +kernel) s62219x0_1 p62219x0_3 (by decide +kernel))
private theorem g62219 : Mixed 62220 62233 := from_sparse (skip_interval (n:=13) (w:=0x8068080604058083210018085604) (by decide +kernel))
private theorem s62233x0_1 : Sum (candidate 62233) 1 166 (-343) := checked (by decide +kernel)
private theorem p62233x0_1 : Sum (page 62233) 0 32 14849 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62233x1_2 : Sum (page 62233) 32 32 (-11925) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62233x2_3 : Sum (page 62233) 64 30 (-21836) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62233x1_3 : Sum (page 62233) 32 62 (-33761) := join (a:=32) (n:=32) (m:=30) (z:=(-11925)) (w:=(-21836)) p62233x1_2 p62233x2_3
private theorem p62233x0_3 : Sum (page 62233) 0 94 (-18912) := join (a:=0) (n:=32) (m:=62) (z:=14849) (w:=(-33761)) p62233x0_1 p62233x1_3
private theorem r62233 : Mixed 62233 62234 := rect_one (certify (K:=166) (blocks:=94) (s:=(-343)) (t:=(-18912)) (by decide +kernel) s62233x0_1 p62233x0_3 (by decide +kernel))
private theorem g62233 : Mixed 62234 62273 := from_sparse (skip_interval (n:=39) (w:=0x1001202248108e020182026020b8100602068400a02048100e0205820060202810860201880da02038103602) (by decide +kernel))
private theorem s62273x0_1 : Sum (candidate 62273) 1 166 (-309) := checked (by decide +kernel)
private theorem p62273x0_1 : Sum (page 62273) 0 32 14728 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62273x1_2 : Sum (page 62273) 32 32 (-11900) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62273x2_3 : Sum (page 62273) 64 30 (-21774) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62273x1_3 : Sum (page 62273) 32 62 (-33674) := join (a:=32) (n:=32) (m:=30) (z:=(-11900)) (w:=(-21774)) p62273x1_2 p62273x2_3
private theorem p62273x0_3 : Sum (page 62273) 0 94 (-18946) := join (a:=0) (n:=32) (m:=62) (z:=14728) (w:=(-33674)) p62273x0_1 p62273x1_3
private theorem r62273 : Mixed 62273 62274 := rect_one (certify (K:=166) (blocks:=94) (s:=(-309)) (t:=(-18946)) (by decide +kernel) s62273x0_1 p62273x0_3 (by decide +kernel))
private theorem g62273 : Mixed 62274 62297 := from_sparse (skip_interval (n:=23) (w:=0x200602038114e02288418e020281006021e8206202018103202) (by decide +kernel))
private theorem s62297x0_1 : Sum (candidate 62297) 1 166 (-296) := checked (by decide +kernel)
private theorem p62297x0_1 : Sum (page 62297) 0 32 14802 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62297x1_2 : Sum (page 62297) 32 32 (-11990) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62297x2_3 : Sum (page 62297) 64 30 (-21771) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62297x1_3 : Sum (page 62297) 32 62 (-33761) := join (a:=32) (n:=32) (m:=30) (z:=(-11990)) (w:=(-21771)) p62297x1_2 p62297x2_3
private theorem p62297x0_3 : Sum (page 62297) 0 94 (-18959) := join (a:=0) (n:=32) (m:=62) (z:=14802) (w:=(-33761)) p62297x0_1 p62297x1_3
private theorem r62297 : Mixed 62297 62298 := rect_one (certify (K:=166) (blocks:=94) (s:=(-296)) (t:=(-18959)) (by decide +kernel) s62297x0_1 p62297x0_3 (by decide +kernel))
private theorem g62297 : Mixed 62298 62299 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s62299x0_1 : Sum (candidate 62299) 1 166 (-280) := checked (by decide +kernel)
private theorem p62299x0_1 : Sum (page 62299) 0 32 14815 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62299x1_2 : Sum (page 62299) 32 32 (-12002) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62299x2_3 : Sum (page 62299) 64 30 (-21788) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62299x1_3 : Sum (page 62299) 32 62 (-33790) := join (a:=32) (n:=32) (m:=30) (z:=(-12002)) (w:=(-21788)) p62299x1_2 p62299x2_3
private theorem p62299x0_3 : Sum (page 62299) 0 94 (-18975) := join (a:=0) (n:=32) (m:=62) (z:=14815) (w:=(-33790)) p62299x0_1 p62299x1_3
private theorem r62299 : Mixed 62299 62300 := rect_one (certify (K:=166) (blocks:=94) (s:=(-280)) (t:=(-18975)) (by decide +kernel) s62299x0_1 p62299x0_3 (by decide +kernel))
private theorem g62299 : Mixed 62300 62303 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s62303x0_1 : Sum (candidate 62303) 1 166 (-303) := checked (by decide +kernel)
private theorem p62303x0_1 : Sum (page 62303) 0 32 14834 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62303x1_2 : Sum (page 62303) 32 32 (-11983) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62303x2_3 : Sum (page 62303) 64 30 (-21803) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62303x1_3 : Sum (page 62303) 32 62 (-33786) := join (a:=32) (n:=32) (m:=30) (z:=(-11983)) (w:=(-21803)) p62303x1_2 p62303x2_3
private theorem p62303x0_3 : Sum (page 62303) 0 94 (-18952) := join (a:=0) (n:=32) (m:=62) (z:=14834) (w:=(-33786)) p62303x0_1 p62303x1_3
private theorem r62303 : Mixed 62303 62304 := rect_one (certify (K:=166) (blocks:=94) (s:=(-303)) (t:=(-18952)) (by decide +kernel) s62303x0_1 p62303x0_3 (by decide +kernel))
private theorem g62303 : Mixed 62304 62311 := from_sparse (skip_interval (n:=7) (w:=0x81a04048080a20) (by decide +kernel))
private theorem s62311x0_1 : Sum (candidate 62311) 1 166 (-297) := checked (by decide +kernel)
private theorem p62311x0_1 : Sum (page 62311) 0 32 14841 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62311x1_2 : Sum (page 62311) 32 32 (-12002) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62311x2_3 : Sum (page 62311) 64 30 (-21797) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62311x1_3 : Sum (page 62311) 32 62 (-33799) := join (a:=32) (n:=32) (m:=30) (z:=(-12002)) (w:=(-21797)) p62311x1_2 p62311x2_3
private theorem p62311x0_3 : Sum (page 62311) 0 94 (-18958) := join (a:=0) (n:=32) (m:=62) (z:=14841) (w:=(-33799)) p62311x0_1 p62311x1_3
private theorem r62311 : Mixed 62311 62312 := rect_one (certify (K:=166) (blocks:=94) (s:=(-297)) (t:=(-18958)) (by decide +kernel) s62311x0_1 p62311x0_3 (by decide +kernel))
private theorem g62311 : Mixed 62312 62323 := from_sparse (skip_interval (n:=11) (w:=0x80e1001808ca04028080608) (by decide +kernel))
private theorem s62323x0_1 : Sum (candidate 62323) 1 166 (-367) := checked (by decide +kernel)
private theorem p62323x0_1 : Sum (page 62323) 0 32 14820 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62323x1_2 : Sum (page 62323) 32 32 (-11952) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62323x2_3 : Sum (page 62323) 64 30 (-21756) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62323x1_3 : Sum (page 62323) 32 62 (-33708) := join (a:=32) (n:=32) (m:=30) (z:=(-11952)) (w:=(-21756)) p62323x1_2 p62323x2_3
private theorem p62323x0_3 : Sum (page 62323) 0 94 (-18888) := join (a:=0) (n:=32) (m:=62) (z:=14820) (w:=(-33708)) p62323x0_1 p62323x1_3
private theorem r62323 : Mixed 62323 62324 := rect_one (certify (K:=166) (blocks:=94) (s:=(-367)) (t:=(-18888)) (by decide +kernel) s62323x0_1 p62323x0_3 (by decide +kernel))
private theorem g62323 : Mixed 62324 62327 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s62327x0_1 : Sum (candidate 62327) 1 166 (-356) := checked (by decide +kernel)
private theorem p62327x0_1 : Sum (page 62327) 0 32 14783 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62327x1_2 : Sum (page 62327) 32 32 (-11944) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62327x2_3 : Sum (page 62327) 64 30 (-21738) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62327x1_3 : Sum (page 62327) 32 62 (-33682) := join (a:=32) (n:=32) (m:=30) (z:=(-11944)) (w:=(-21738)) p62327x1_2 p62327x2_3
private theorem p62327x0_3 : Sum (page 62327) 0 94 (-18899) := join (a:=0) (n:=32) (m:=62) (z:=14783) (w:=(-33682)) p62327x0_1 p62327x1_3
private theorem r62327 : Mixed 62327 62328 := rect_one (certify (K:=166) (blocks:=94) (s:=(-356)) (t:=(-18899)) (by decide +kernel) s62327x0_1 p62327x0_3 (by decide +kernel))
private theorem g62327 : Mixed 62328 62347 := from_sparse (skip_interval (n:=19) (w:=0x80a080d8083e0408808068002808a604018093a08) (by decide +kernel))
private theorem s62347x0_1 : Sum (candidate 62347) 1 166 (-344) := checked (by decide +kernel)
private theorem p62347x0_1 : Sum (page 62347) 0 32 14692 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62347x1_2 : Sum (page 62347) 32 32 (-11867) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62347x2_3 : Sum (page 62347) 64 30 (-21736) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62347x1_3 : Sum (page 62347) 32 62 (-33603) := join (a:=32) (n:=32) (m:=30) (z:=(-11867)) (w:=(-21736)) p62347x1_2 p62347x2_3
private theorem p62347x0_3 : Sum (page 62347) 0 94 (-18911) := join (a:=0) (n:=32) (m:=62) (z:=14692) (w:=(-33603)) p62347x0_1 p62347x1_3
private theorem r62347 : Mixed 62347 62348 := rect_one (certify (K:=166) (blocks:=94) (s:=(-344)) (t:=(-18911)) (by decide +kernel) s62347x0_1 p62347x0_3 (by decide +kernel))
private theorem g62347 : Mixed 62348 62351 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s62351x0_1 : Sum (candidate 62351) 1 166 (-378) := checked (by decide +kernel)
private theorem p62351x0_1 : Sum (page 62351) 0 32 14701 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62351x1_2 : Sum (page 62351) 32 32 (-11869) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62351x2_3 : Sum (page 62351) 64 30 (-21709) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62351x1_3 : Sum (page 62351) 32 62 (-33578) := join (a:=32) (n:=32) (m:=30) (z:=(-11869)) (w:=(-21709)) p62351x1_2 p62351x2_3
private theorem p62351x0_3 : Sum (page 62351) 0 94 (-18877) := join (a:=0) (n:=32) (m:=62) (z:=14701) (w:=(-33578)) p62351x0_1 p62351x1_3
private theorem r62351 : Mixed 62351 62352 := rect_one (certify (K:=166) (blocks:=94) (s:=(-378)) (t:=(-18877)) (by decide +kernel) s62351x0_1 p62351x0_3 (by decide +kernel))
private theorem g62351 : Mixed 62352 62383 := from_sparse (skip_interval (n:=31) (w:=0x816040480862083e8080604308085e20018080a0403808120805808fe04018082e10) (by decide +kernel))
private theorem s62383x0_1 : Sum (candidate 62383) 1 166 (-367) := checked (by decide +kernel)
private theorem p62383x0_1 : Sum (page 62383) 0 32 14771 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62383x1_2 : Sum (page 62383) 32 32 (-11900) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62383x2_3 : Sum (page 62383) 64 30 (-21759) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62383x1_3 : Sum (page 62383) 32 62 (-33659) := join (a:=32) (n:=32) (m:=30) (z:=(-11900)) (w:=(-21759)) p62383x1_2 p62383x2_3
private theorem p62383x0_3 : Sum (page 62383) 0 94 (-18888) := join (a:=0) (n:=32) (m:=62) (z:=14771) (w:=(-33659)) p62383x0_1 p62383x1_3
private theorem r62383 : Mixed 62383 62384 := rect_one (certify (K:=166) (blocks:=94) (s:=(-367)) (t:=(-18888)) (by decide +kernel) s62383x0_1 p62383x0_3 (by decide +kernel))
private theorem g62383 : Mixed 62384 62401 := from_sparse (skip_interval (n:=17) (w:=0x400b808360402808560801808b204068080610) (by decide +kernel))
private theorem s62401x0_1 : Sum (candidate 62401) 1 166 (-373) := checked (by decide +kernel)
private theorem p62401x0_1 : Sum (page 62401) 0 32 14760 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62401x1_2 : Sum (page 62401) 32 32 (-11914) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62401x2_3 : Sum (page 62401) 64 30 (-21728) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62401x1_3 : Sum (page 62401) 32 62 (-33642) := join (a:=32) (n:=32) (m:=30) (z:=(-11914)) (w:=(-21728)) p62401x1_2 p62401x2_3
private theorem p62401x0_3 : Sum (page 62401) 0 94 (-18882) := join (a:=0) (n:=32) (m:=62) (z:=14760) (w:=(-33642)) p62401x0_1 p62401x1_3
private theorem r62401 : Mixed 62401 62402 := rect_one (certify (K:=166) (blocks:=94) (s:=(-373)) (t:=(-18882)) (by decide +kernel) s62401x0_1 p62401x0_3 (by decide +kernel))
private theorem g62401 : Mixed 62402 62417 := from_sparse (skip_interval (n:=15) (w:=0x401202068111602018202202028100602) (by decide +kernel))
private theorem s62417x0_1 : Sum (candidate 62417) 1 166 (-438) := checked (by decide +kernel)
private theorem p62417x0_1 : Sum (page 62417) 0 32 14736 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62417x1_2 : Sum (page 62417) 32 32 (-11825) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62417x2_3 : Sum (page 62417) 64 30 (-21728) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62417x1_3 : Sum (page 62417) 32 62 (-33553) := join (a:=32) (n:=32) (m:=30) (z:=(-11825)) (w:=(-21728)) p62417x1_2 p62417x2_3
private theorem p62417x0_3 : Sum (page 62417) 0 94 (-18817) := join (a:=0) (n:=32) (m:=62) (z:=14736) (w:=(-33553)) p62417x0_1 p62417x1_3
private theorem r62417 : Mixed 62417 62418 := rect_one (certify (K:=166) (blocks:=94) (s:=(-438)) (t:=(-18817)) (by decide +kernel) s62417x0_1 p62417x0_3 (by decide +kernel))
private theorem g62417 : Mixed 62418 62423 := from_sparse (skip_interval (n:=5) (w:=0x2018100e02) (by decide +kernel))
private theorem s62423x0_1 : Sum (candidate 62423) 1 166 (-422) := checked (by decide +kernel)
private theorem p62423x0_1 : Sum (page 62423) 0 32 14741 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62423x1_2 : Sum (page 62423) 32 32 (-11833) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62423x2_3 : Sum (page 62423) 64 30 (-21741) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62423x1_3 : Sum (page 62423) 32 62 (-33574) := join (a:=32) (n:=32) (m:=30) (z:=(-11833)) (w:=(-21741)) p62423x1_2 p62423x2_3
private theorem p62423x0_3 : Sum (page 62423) 0 94 (-18833) := join (a:=0) (n:=32) (m:=62) (z:=14741) (w:=(-33574)) p62423x0_1 p62423x1_3
private theorem r62423 : Mixed 62423 62424 := rect_one (certify (K:=166) (blocks:=94) (s:=(-422)) (t:=(-18833)) (by decide +kernel) s62423x0_1 p62423x0_3 (by decide +kernel))
private theorem g62423 : Mixed 62424 62459 := from_sparse (skip_interval (n:=35) (w:=0x80608028095a04798098a10038080604148082208018083a040280812204a8094604018083208) (by decide +kernel))
private theorem s62459x0_1 : Sum (candidate 62459) 1 166 (-514) := checked (by decide +kernel)
private theorem p62459x0_1 : Sum (page 62459) 0 32 14734 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62459x1_2 : Sum (page 62459) 32 32 (-11810) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62459x2_3 : Sum (page 62459) 64 30 (-21665) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62459x1_3 : Sum (page 62459) 32 62 (-33475) := join (a:=32) (n:=32) (m:=30) (z:=(-11810)) (w:=(-21665)) p62459x1_2 p62459x2_3
private theorem p62459x0_3 : Sum (page 62459) 0 94 (-18741) := join (a:=0) (n:=32) (m:=62) (z:=14734) (w:=(-33475)) p62459x0_1 p62459x1_3
private theorem r62459 : Mixed 62459 62460 := rect_one (certify (K:=166) (blocks:=94) (s:=(-514)) (t:=(-18741)) (by decide +kernel) s62459x0_1 p62459x0_3 (by decide +kernel))
private theorem g62459 : Mixed 62460 62467 := from_sparse (skip_interval (n:=7) (w:=0x80a3d018080e04) (by decide +kernel))
private theorem s62467x0_1 : Sum (candidate 62467) 1 166 (-451) := checked (by decide +kernel)
private theorem p62467x0_1 : Sum (page 62467) 0 32 14752 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62467x1_2 : Sum (page 62467) 32 32 (-11858) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62467x2_3 : Sum (page 62467) 64 30 (-21698) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62467x1_3 : Sum (page 62467) 32 62 (-33556) := join (a:=32) (n:=32) (m:=30) (z:=(-11858)) (w:=(-21698)) p62467x1_2 p62467x2_3
private theorem p62467x0_3 : Sum (page 62467) 0 94 (-18804) := join (a:=0) (n:=32) (m:=62) (z:=14752) (w:=(-33556)) p62467x0_1 p62467x1_3
private theorem r62467 : Mixed 62467 62468 := rect_one (certify (K:=166) (blocks:=94) (s:=(-451)) (t:=(-18804)) (by decide +kernel) s62467x0_1 p62467x0_3 (by decide +kernel))
private theorem g62467 : Mixed 62468 62473 := from_sparse (skip_interval (n:=5) (w:=0x8598081204) (by decide +kernel))
private theorem s62473x0_1 : Sum (candidate 62473) 1 166 (-440) := checked (by decide +kernel)
private theorem p62473x0_1 : Sum (page 62473) 0 32 14760 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62473x1_2 : Sum (page 62473) 32 32 (-11858) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62473x2_3 : Sum (page 62473) 64 30 (-21717) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62473x1_3 : Sum (page 62473) 32 62 (-33575) := join (a:=32) (n:=32) (m:=30) (z:=(-11858)) (w:=(-21717)) p62473x1_2 p62473x2_3
private theorem p62473x0_3 : Sum (page 62473) 0 94 (-18815) := join (a:=0) (n:=32) (m:=62) (z:=14760) (w:=(-33575)) p62473x0_1 p62473x1_3
private theorem r62473 : Mixed 62473 62474 := rect_one (certify (K:=166) (blocks:=94) (s:=(-440)) (t:=(-18815)) (by decide +kernel) s62473x0_1 p62473x0_3 (by decide +kernel))
private theorem g62473 : Mixed 62474 62477 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s62477x0_1 : Sum (candidate 62477) 1 166 (-412) := checked (by decide +kernel)
private theorem p62477x0_1 : Sum (page 62477) 0 32 14754 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62477x1_2 : Sum (page 62477) 32 32 (-11887) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62477x2_3 : Sum (page 62477) 64 30 (-21710) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62477x1_3 : Sum (page 62477) 32 62 (-33597) := join (a:=32) (n:=32) (m:=30) (z:=(-11887)) (w:=(-21710)) p62477x1_2 p62477x2_3
private theorem p62477x0_3 : Sum (page 62477) 0 94 (-18843) := join (a:=0) (n:=32) (m:=62) (z:=14754) (w:=(-33597)) p62477x0_1 p62477x1_3
private theorem r62477 : Mixed 62477 62478 := rect_one (certify (K:=166) (blocks:=94) (s:=(-412)) (t:=(-18843)) (by decide +kernel) s62477x0_1 p62477x0_3 (by decide +kernel))
private theorem g62477 : Mixed 62478 62483 := from_sparse (skip_interval (n:=5) (w:=0x2018405602) (by decide +kernel))
private theorem s62483x0_1 : Sum (candidate 62483) 1 166 (-401) := checked (by decide +kernel)
private theorem p62483x0_1 : Sum (page 62483) 0 32 14752 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62483x1_2 : Sum (page 62483) 32 32 (-11880) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62483x2_3 : Sum (page 62483) 64 30 (-21726) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62483x1_3 : Sum (page 62483) 32 62 (-33606) := join (a:=32) (n:=32) (m:=30) (z:=(-11880)) (w:=(-21726)) p62483x1_2 p62483x2_3
private theorem p62483x0_3 : Sum (page 62483) 0 94 (-18854) := join (a:=0) (n:=32) (m:=62) (z:=14752) (w:=(-33606)) p62483x0_1 p62483x1_3
private theorem r62483 : Mixed 62483 62484 := rect_one (certify (K:=166) (blocks:=94) (s:=(-401)) (t:=(-18854)) (by decide +kernel) s62483x0_1 p62483x0_3 (by decide +kernel))
private theorem g62483 : Mixed 62484 62497 := from_sparse (skip_interval (n:=13) (w:=0x20028080604058080e08048080a04) (by decide +kernel))
private theorem s62497x0_1 : Sum (candidate 62497) 1 166 (-334) := checked (by decide +kernel)
private theorem p62497x0_1 : Sum (page 62497) 0 32 14720 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62497x1_2 : Sum (page 62497) 32 32 (-11892) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62497x2_3 : Sum (page 62497) 64 30 (-21749) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62497x1_3 : Sum (page 62497) 32 62 (-33641) := join (a:=32) (n:=32) (m:=30) (z:=(-11892)) (w:=(-21749)) p62497x1_2 p62497x2_3
private theorem p62497x0_3 : Sum (page 62497) 0 94 (-18921) := join (a:=0) (n:=32) (m:=62) (z:=14720) (w:=(-33641)) p62497x0_1 p62497x1_3
private theorem r62497 : Mixed 62497 62498 := rect_one (certify (K:=166) (blocks:=94) (s:=(-334)) (t:=(-18921)) (by decide +kernel) s62497x0_1 p62497x0_3 (by decide +kernel))
private theorem g62497 : Mixed 62498 62501 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s62501x0_1 : Sum (candidate 62501) 1 166 (-375) := checked (by decide +kernel)
private theorem p62501x0_1 : Sum (page 62501) 0 32 14740 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62501x1_2 : Sum (page 62501) 32 32 (-11874) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62501x2_3 : Sum (page 62501) 64 30 (-21746) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62501x1_3 : Sum (page 62501) 32 62 (-33620) := join (a:=32) (n:=32) (m:=30) (z:=(-11874)) (w:=(-21746)) p62501x1_2 p62501x2_3
private theorem p62501x0_3 : Sum (page 62501) 0 94 (-18880) := join (a:=0) (n:=32) (m:=62) (z:=14740) (w:=(-33620)) p62501x0_1 p62501x1_3
private theorem r62501 : Mixed 62501 62502 := rect_one (certify (K:=166) (blocks:=94) (s:=(-375)) (t:=(-18880)) (by decide +kernel) s62501x0_1 p62501x0_3 (by decide +kernel))
private theorem g62501 : Mixed 62502 62507 := from_sparse (skip_interval (n:=5) (w:=0x20d8200e02) (by decide +kernel))
private theorem s62507x0_1 : Sum (candidate 62507) 1 166 (-357) := checked (by decide +kernel)
private theorem p62507x0_1 : Sum (page 62507) 0 32 14713 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62507x1_2 : Sum (page 62507) 32 32 (-11884) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62507x2_3 : Sum (page 62507) 64 30 (-21727) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62507x1_3 : Sum (page 62507) 32 62 (-33611) := join (a:=32) (n:=32) (m:=30) (z:=(-11884)) (w:=(-21727)) p62507x1_2 p62507x2_3
private theorem p62507x0_3 : Sum (page 62507) 0 94 (-18898) := join (a:=0) (n:=32) (m:=62) (z:=14713) (w:=(-33611)) p62507x0_1 p62507x1_3
private theorem r62507 : Mixed 62507 62508 := rect_one (certify (K:=166) (blocks:=94) (s:=(-357)) (t:=(-18898)) (by decide +kernel) s62507x0_1 p62507x0_3 (by decide +kernel))
private theorem g62507 : Mixed 62508 62533 := from_sparse (skip_interval (n:=25) (w:=0x40380806400f808320404808ce08328080604028081610018082204) (by decide +kernel))
private theorem s62533x0_1 : Sum (candidate 62533) 1 166 (-446) := checked (by decide +kernel)
private theorem p62533x0_1 : Sum (page 62533) 0 32 14702 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62533x1_2 : Sum (page 62533) 32 32 (-11831) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62533x2_3 : Sum (page 62533) 64 30 (-21680) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62533x1_3 : Sum (page 62533) 32 62 (-33511) := join (a:=32) (n:=32) (m:=30) (z:=(-11831)) (w:=(-21680)) p62533x1_2 p62533x2_3
private theorem p62533x0_3 : Sum (page 62533) 0 94 (-18809) := join (a:=0) (n:=32) (m:=62) (z:=14702) (w:=(-33511)) p62533x0_1 p62533x1_3
private theorem r62533 : Mixed 62533 62534 := rect_one (certify (K:=166) (blocks:=94) (s:=(-446)) (t:=(-18809)) (by decide +kernel) s62533x0_1 p62533x0_3 (by decide +kernel))
private theorem g62533 : Mixed 62534 62539 := from_sparse (skip_interval (n:=5) (w:=0x20b8200602) (by decide +kernel))
private theorem s62539x0_1 : Sum (candidate 62539) 1 166 (-422) := checked (by decide +kernel)
private theorem p62539x0_1 : Sum (page 62539) 0 32 14717 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62539x1_2 : Sum (page 62539) 32 32 (-11856) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62539x2_3 : Sum (page 62539) 64 30 (-21694) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62539x1_3 : Sum (page 62539) 32 62 (-33550) := join (a:=32) (n:=32) (m:=30) (z:=(-11856)) (w:=(-21694)) p62539x1_2 p62539x2_3
private theorem p62539x0_3 : Sum (page 62539) 0 94 (-18833) := join (a:=0) (n:=32) (m:=62) (z:=14717) (w:=(-33550)) p62539x0_1 p62539x1_3
private theorem r62539 : Mixed 62539 62540 := rect_one (certify (K:=166) (blocks:=94) (s:=(-422)) (t:=(-18833)) (by decide +kernel) s62539x0_1 p62539x0_3 (by decide +kernel))
private theorem g62539 : Mixed 62540 62549 := from_sparse (skip_interval (n:=9) (w:=0x4018080a10068081204) (by decide +kernel))
private theorem s62549x0_1 : Sum (candidate 62549) 1 166 (-354) := checked (by decide +kernel)
private theorem p62549x0_1 : Sum (page 62549) 0 32 14691 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62549x1_2 : Sum (page 62549) 32 32 (-11924) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62549x2_3 : Sum (page 62549) 64 30 (-21668) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62549x1_3 : Sum (page 62549) 32 62 (-33592) := join (a:=32) (n:=32) (m:=30) (z:=(-11924)) (w:=(-21668)) p62549x1_2 p62549x2_3
private theorem p62549x0_3 : Sum (page 62549) 0 94 (-18901) := join (a:=0) (n:=32) (m:=62) (z:=14691) (w:=(-33592)) p62549x0_1 p62549x1_3
private theorem r62549 : Mixed 62549 62550 := rect_one (certify (K:=166) (blocks:=94) (s:=(-354)) (t:=(-18901)) (by decide +kernel) s62549x0_1 p62549x0_3 (by decide +kernel))
private theorem g62549 : Mixed 62550 62563 := from_sparse (skip_interval (n:=13) (w:=0x2248803602178100a02018208e02) (by decide +kernel))
private theorem s62563x0_1 : Sum (candidate 62563) 1 166 (-339) := checked (by decide +kernel)
private theorem p62563x0_1 : Sum (page 62563) 0 32 14703 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62563x1_2 : Sum (page 62563) 32 32 (-11925) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62563x2_3 : Sum (page 62563) 64 30 (-21694) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62563x1_3 : Sum (page 62563) 32 62 (-33619) := join (a:=32) (n:=32) (m:=30) (z:=(-11925)) (w:=(-21694)) p62563x1_2 p62563x2_3
private theorem p62563x0_3 : Sum (page 62563) 0 94 (-18916) := join (a:=0) (n:=32) (m:=62) (z:=14703) (w:=(-33619)) p62563x0_1 p62563x1_3
private theorem r62563 : Mixed 62563 62564 := rect_one (certify (K:=166) (blocks:=94) (s:=(-339)) (t:=(-18916)) (by decide +kernel) s62563x0_1 p62563x0_3 (by decide +kernel))
private theorem g62563 : Mixed 62564 62581 := from_sparse (skip_interval (n:=17) (w:=0x40580812100c8086204018081a08098080604) (by decide +kernel))
private theorem s62581x0_1 : Sum (candidate 62581) 1 166 (-400) := checked (by decide +kernel)
private theorem p62581x0_1 : Sum (page 62581) 0 32 14727 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62581x1_2 : Sum (page 62581) 32 32 (-11872) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62581x2_3 : Sum (page 62581) 64 30 (-21710) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62581x1_3 : Sum (page 62581) 32 62 (-33582) := join (a:=32) (n:=32) (m:=30) (z:=(-11872)) (w:=(-21710)) p62581x1_2 p62581x2_3
private theorem p62581x0_3 : Sum (page 62581) 0 94 (-18855) := join (a:=0) (n:=32) (m:=62) (z:=14727) (w:=(-33582)) p62581x0_1 p62581x1_3
private theorem r62581 : Mixed 62581 62582 := rect_one (certify (K:=166) (blocks:=94) (s:=(-400)) (t:=(-18855)) (by decide +kernel) s62581x0_1 p62581x0_3 (by decide +kernel))
private theorem g62581 : Mixed 62582 62591 := from_sparse (skip_interval (n:=9) (w:=0x2018100e02028200602) (by decide +kernel))
private theorem s62591x0_1 : Sum (candidate 62591) 1 165 (-335) := checked (by decide +kernel)
private theorem p62591x0_1 : Sum (page 62591) 0 32 14686 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62591x1_2 : Sum (page 62591) 32 32 (-11812) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62591x2_3 : Sum (page 62591) 64 30 (-21678) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62591x1_3 : Sum (page 62591) 32 62 (-33490) := join (a:=32) (n:=32) (m:=30) (z:=(-11812)) (w:=(-21678)) p62591x1_2 p62591x2_3
private theorem p62591x0_3 : Sum (page 62591) 0 94 (-18804) := join (a:=0) (n:=32) (m:=62) (z:=14686) (w:=(-33490)) p62591x0_1 p62591x1_3
private theorem r62591 : Mixed 62591 62592 := rect_one (certify (K:=165) (blocks:=94) (s:=(-335)) (t:=(-18804)) (by decide +kernel) s62591x0_1 p62591x0_3 (by decide +kernel))
private theorem g62591 : Mixed 62592 62597 := from_sparse (skip_interval (n:=5) (w:=0x4048086a80) (by decide +kernel))
private theorem s62597x0_1 : Sum (candidate 62597) 1 165 (-356) := checked (by decide +kernel)
private theorem p62597x0_1 : Sum (page 62597) 0 32 14709 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62597x1_2 : Sum (page 62597) 32 32 (-11816) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62597x2_3 : Sum (page 62597) 64 30 (-21676) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62597x1_3 : Sum (page 62597) 32 62 (-33492) := join (a:=32) (n:=32) (m:=30) (z:=(-11816)) (w:=(-21676)) p62597x1_2 p62597x2_3
private theorem p62597x0_3 : Sum (page 62597) 0 94 (-18783) := join (a:=0) (n:=32) (m:=62) (z:=14709) (w:=(-33492)) p62597x0_1 p62597x1_3
private theorem r62597 : Mixed 62597 62598 := rect_one (certify (K:=165) (blocks:=94) (s:=(-356)) (t:=(-18783)) (by decide +kernel) s62597x0_1 p62597x0_3 (by decide +kernel))
private theorem g62597 : Mixed 62598 62603 := from_sparse (skip_interval (n:=5) (w:=0x2018207602) (by decide +kernel))
private theorem s62603x0_1 : Sum (candidate 62603) 1 165 (-339) := checked (by decide +kernel)
private theorem p62603x0_1 : Sum (page 62603) 0 32 14747 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62603x1_2 : Sum (page 62603) 32 32 (-11876) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62603x2_3 : Sum (page 62603) 64 30 (-21671) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62603x1_3 : Sum (page 62603) 32 62 (-33547) := join (a:=32) (n:=32) (m:=30) (z:=(-11876)) (w:=(-21671)) p62603x1_2 p62603x2_3
private theorem p62603x0_3 : Sum (page 62603) 0 94 (-18800) := join (a:=0) (n:=32) (m:=62) (z:=14747) (w:=(-33547)) p62603x0_1 p62603x1_3
private theorem r62603 : Mixed 62603 62604 := rect_one (certify (K:=165) (blocks:=94) (s:=(-339)) (t:=(-18800)) (by decide +kernel) s62603x0_1 p62603x0_3 (by decide +kernel))
private theorem g62603 : Mixed 62604 62617 := from_sparse (skip_interval (n:=13) (w:=0x802808a204088091210018080a04) (by decide +kernel))
private theorem s62617x0_1 : Sum (candidate 62617) 1 165 (-349) := checked (by decide +kernel)
private theorem p62617x0_1 : Sum (page 62617) 0 32 14732 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62617x1_2 : Sum (page 62617) 32 32 (-11842) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62617x2_3 : Sum (page 62617) 64 30 (-21680) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62617x1_3 : Sum (page 62617) 32 62 (-33522) := join (a:=32) (n:=32) (m:=30) (z:=(-11842)) (w:=(-21680)) p62617x1_2 p62617x2_3
private theorem p62617x0_3 : Sum (page 62617) 0 94 (-18790) := join (a:=0) (n:=32) (m:=62) (z:=14732) (w:=(-33522)) p62617x0_1 p62617x1_3
private theorem r62617 : Mixed 62617 62618 := rect_one (certify (K:=165) (blocks:=94) (s:=(-349)) (t:=(-18790)) (by decide +kernel) s62617x0_1 p62617x0_3 (by decide +kernel))
private theorem g62617 : Mixed 62618 62627 := from_sparse (skip_interval (n:=9) (w:=0x2018801602068100602) (by decide +kernel))
private theorem s62627x0_1 : Sum (candidate 62627) 1 165 (-335) := checked (by decide +kernel)
private theorem p62627x0_1 : Sum (page 62627) 0 32 14711 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62627x1_2 : Sum (page 62627) 32 32 (-11864) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62627x2_3 : Sum (page 62627) 64 30 (-21651) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62627x1_3 : Sum (page 62627) 32 62 (-33515) := join (a:=32) (n:=32) (m:=30) (z:=(-11864)) (w:=(-21651)) p62627x1_2 p62627x2_3
private theorem p62627x0_3 : Sum (page 62627) 0 94 (-18804) := join (a:=0) (n:=32) (m:=62) (z:=14711) (w:=(-33515)) p62627x0_1 p62627x1_3
private theorem r62627 : Mixed 62627 62628 := rect_one (certify (K:=165) (blocks:=94) (s:=(-335)) (t:=(-18804)) (by decide +kernel) s62627x0_1 p62627x0_3 (by decide +kernel))
private theorem g62627 : Mixed 62628 62633 := from_sparse (skip_interval (n:=5) (w:=0x8048080e04) (by decide +kernel))
private theorem s62633x0_1 : Sum (candidate 62633) 1 165 (-317) := checked (by decide +kernel)
private theorem p62633x0_1 : Sum (page 62633) 0 32 14646 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62633x1_2 : Sum (page 62633) 32 32 (-11829) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62633x2_3 : Sum (page 62633) 64 30 (-21639) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62633x1_3 : Sum (page 62633) 32 62 (-33468) := join (a:=32) (n:=32) (m:=30) (z:=(-11829)) (w:=(-21639)) p62633x1_2 p62633x2_3
private theorem p62633x0_3 : Sum (page 62633) 0 94 (-18822) := join (a:=0) (n:=32) (m:=62) (z:=14646) (w:=(-33468)) p62633x0_1 p62633x1_3
private theorem r62633 : Mixed 62633 62634 := rect_one (certify (K:=165) (blocks:=94) (s:=(-317)) (t:=(-18822)) (by decide +kernel) s62633x0_1 p62633x0_3 (by decide +kernel))
private theorem g62633 : Mixed 62634 62639 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s62639x0_1 : Sum (candidate 62639) 1 165 (-379) := checked (by decide +kernel)
private theorem p62639x0_1 : Sum (page 62639) 0 32 14640 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62639x1_2 : Sum (page 62639) 32 32 (-11788) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62639x2_3 : Sum (page 62639) 64 30 (-21612) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62639x1_3 : Sum (page 62639) 32 62 (-33400) := join (a:=32) (n:=32) (m:=30) (z:=(-11788)) (w:=(-21612)) p62639x1_2 p62639x2_3
private theorem p62639x0_3 : Sum (page 62639) 0 94 (-18760) := join (a:=0) (n:=32) (m:=62) (z:=14640) (w:=(-33400)) p62639x0_1 p62639x1_3
private theorem r62639 : Mixed 62639 62640 := rect_one (certify (K:=165) (blocks:=94) (s:=(-379)) (t:=(-18760)) (by decide +kernel) s62639x0_1 p62639x0_3 (by decide +kernel))
private theorem g62639 : Mixed 62640 62653 := from_sparse (skip_interval (n:=13) (w:=0x40f8081208068080a04018084a10) (by decide +kernel))
private theorem s62653x0_1 : Sum (candidate 62653) 1 165 (-345) := checked (by decide +kernel)
private theorem p62653x0_1 : Sum (page 62653) 0 32 14629 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62653x1_2 : Sum (page 62653) 32 32 (-11799) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62653x2_3 : Sum (page 62653) 64 30 (-21624) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62653x1_3 : Sum (page 62653) 32 62 (-33423) := join (a:=32) (n:=32) (m:=30) (z:=(-11799)) (w:=(-21624)) p62653x1_2 p62653x2_3
private theorem p62653x0_3 : Sum (page 62653) 0 94 (-18794) := join (a:=0) (n:=32) (m:=62) (z:=14629) (w:=(-33423)) p62653x0_1 p62653x1_3
private theorem r62653 : Mixed 62653 62654 := rect_one (certify (K:=165) (blocks:=94) (s:=(-345)) (t:=(-18794)) (by decide +kernel) s62653x0_1 p62653x0_3 (by decide +kernel))
private theorem g62653 : Mixed 62654 62659 := from_sparse (skip_interval (n:=5) (w:=0x2039000602) (by decide +kernel))
private theorem s62659x0_1 : Sum (candidate 62659) 1 165 (-398) := checked (by decide +kernel)
private theorem p62659x0_1 : Sum (page 62659) 0 32 14666 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62659x1_2 : Sum (page 62659) 32 32 (-11783) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62659x2_3 : Sum (page 62659) 64 30 (-21624) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62659x1_3 : Sum (page 62659) 32 62 (-33407) := join (a:=32) (n:=32) (m:=30) (z:=(-11783)) (w:=(-21624)) p62659x1_2 p62659x2_3
private theorem p62659x0_3 : Sum (page 62659) 0 94 (-18741) := join (a:=0) (n:=32) (m:=62) (z:=14666) (w:=(-33407)) p62659x0_1 p62659x1_3
private theorem r62659 : Mixed 62659 62660 := rect_one (certify (K:=165) (blocks:=94) (s:=(-398)) (t:=(-18741)) (by decide +kernel) s62659x0_1 p62659x0_3 (by decide +kernel))
private theorem g62659 : Mixed 62660 62683 := from_sparse (skip_interval (n:=23) (w:=0x8260801809d2040c8080610188083a040d8080a086f8080604) (by decide +kernel))
private theorem s62683x0_1 : Sum (candidate 62683) 1 165 (-346) := checked (by decide +kernel)
private theorem p62683x0_1 : Sum (page 62683) 0 32 14718 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62683x1_2 : Sum (page 62683) 32 32 (-11858) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62683x2_3 : Sum (page 62683) 64 30 (-21653) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62683x1_3 : Sum (page 62683) 32 62 (-33511) := join (a:=32) (n:=32) (m:=30) (z:=(-11858)) (w:=(-21653)) p62683x1_2 p62683x2_3
private theorem p62683x0_3 : Sum (page 62683) 0 94 (-18793) := join (a:=0) (n:=32) (m:=62) (z:=14718) (w:=(-33511)) p62683x0_1 p62683x1_3
private theorem r62683 : Mixed 62683 62684 := rect_one (certify (K:=165) (blocks:=94) (s:=(-346)) (t:=(-18793)) (by decide +kernel) s62683x0_1 p62683x0_3 (by decide +kernel))
private theorem g62683 : Mixed 62684 62687 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s62687x0_1 : Sum (candidate 62687) 1 165 (-354) := checked (by decide +kernel)
private theorem p62687x0_1 : Sum (page 62687) 0 32 14728 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62687x1_2 : Sum (page 62687) 32 32 (-11871) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62687x2_3 : Sum (page 62687) 64 30 (-21642) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p62687x1_3 : Sum (page 62687) 32 62 (-33513) := join (a:=32) (n:=32) (m:=30) (z:=(-11871)) (w:=(-21642)) p62687x1_2 p62687x2_3
private theorem p62687x0_3 : Sum (page 62687) 0 94 (-18785) := join (a:=0) (n:=32) (m:=62) (z:=14728) (w:=(-33513)) p62687x0_1 p62687x1_3
private theorem r62687 : Mixed 62687 62688 := rect_one (certify (K:=165) (blocks:=94) (s:=(-354)) (t:=(-18785)) (by decide +kernel) s62687x0_1 p62687x0_3 (by decide +kernel))
private theorem g62687 : Mixed 62688 62701 := from_sparse (skip_interval (n:=13) (w:=0x4038080608028088e04018081620) (by decide +kernel))
private theorem h0_1 : Mixed 62137 62138 := r62137
private theorem h1_2 : Mixed 62138 62141 := g62137
private theorem h2_3 : Mixed 62141 62142 := r62141
private theorem h1_3 : Mixed 62138 62142 := mixed_join (b:=62141) h1_2 h2_3
private theorem h0_3 : Mixed 62137 62142 := mixed_join (b:=62138) h0_1 h1_3
private theorem h3_4 : Mixed 62142 62143 := g62141
private theorem h4_5 : Mixed 62143 62144 := r62143
private theorem h5_6 : Mixed 62144 62171 := g62143
private theorem h4_6 : Mixed 62143 62171 := mixed_join (b:=62144) h4_5 h5_6
private theorem h3_6 : Mixed 62142 62171 := mixed_join (b:=62143) h3_4 h4_6
private theorem h0_6 : Mixed 62137 62171 := mixed_join (b:=62142) h0_3 h3_6
private theorem h6_7 : Mixed 62171 62172 := r62171
private theorem h7_8 : Mixed 62172 62189 := g62171
private theorem h8_9 : Mixed 62189 62190 := r62189
private theorem h7_9 : Mixed 62172 62190 := mixed_join (b:=62189) h7_8 h8_9
private theorem h6_9 : Mixed 62171 62190 := mixed_join (b:=62172) h6_7 h7_9
private theorem h9_10 : Mixed 62190 62191 := g62189
private theorem h10_11 : Mixed 62191 62192 := r62191
private theorem h11_12 : Mixed 62192 62201 := g62191
private theorem h10_12 : Mixed 62191 62201 := mixed_join (b:=62192) h10_11 h11_12
private theorem h9_12 : Mixed 62190 62201 := mixed_join (b:=62191) h9_10 h10_12
private theorem h6_12 : Mixed 62171 62201 := mixed_join (b:=62190) h6_9 h9_12
private theorem h0_12 : Mixed 62137 62201 := mixed_join (b:=62171) h0_6 h6_12
private theorem h12_13 : Mixed 62201 62202 := r62201
private theorem h13_14 : Mixed 62202 62207 := g62201
private theorem h14_15 : Mixed 62207 62208 := r62207
private theorem h13_15 : Mixed 62202 62208 := mixed_join (b:=62207) h13_14 h14_15
private theorem h12_15 : Mixed 62201 62208 := mixed_join (b:=62202) h12_13 h13_15
private theorem h15_16 : Mixed 62208 62213 := g62207
private theorem h16_17 : Mixed 62213 62214 := r62213
private theorem h17_18 : Mixed 62214 62219 := g62213
private theorem h16_18 : Mixed 62213 62219 := mixed_join (b:=62214) h16_17 h17_18
private theorem h15_18 : Mixed 62208 62219 := mixed_join (b:=62213) h15_16 h16_18
private theorem h12_18 : Mixed 62201 62219 := mixed_join (b:=62208) h12_15 h15_18
private theorem h18_19 : Mixed 62219 62220 := r62219
private theorem h19_20 : Mixed 62220 62233 := g62219
private theorem h20_21 : Mixed 62233 62234 := r62233
private theorem h19_21 : Mixed 62220 62234 := mixed_join (b:=62233) h19_20 h20_21
private theorem h18_21 : Mixed 62219 62234 := mixed_join (b:=62220) h18_19 h19_21
private theorem h21_22 : Mixed 62234 62273 := g62233
private theorem h22_23 : Mixed 62273 62274 := r62273
private theorem h23_24 : Mixed 62274 62297 := g62273
private theorem h22_24 : Mixed 62273 62297 := mixed_join (b:=62274) h22_23 h23_24
private theorem h21_24 : Mixed 62234 62297 := mixed_join (b:=62273) h21_22 h22_24
private theorem h18_24 : Mixed 62219 62297 := mixed_join (b:=62234) h18_21 h21_24
private theorem h12_24 : Mixed 62201 62297 := mixed_join (b:=62219) h12_18 h18_24
private theorem h0_24 : Mixed 62137 62297 := mixed_join (b:=62201) h0_12 h12_24
private theorem h24_25 : Mixed 62297 62298 := r62297
private theorem h25_26 : Mixed 62298 62299 := g62297
private theorem h26_27 : Mixed 62299 62300 := r62299
private theorem h25_27 : Mixed 62298 62300 := mixed_join (b:=62299) h25_26 h26_27
private theorem h24_27 : Mixed 62297 62300 := mixed_join (b:=62298) h24_25 h25_27
private theorem h27_28 : Mixed 62300 62303 := g62299
private theorem h28_29 : Mixed 62303 62304 := r62303
private theorem h29_30 : Mixed 62304 62311 := g62303
private theorem h28_30 : Mixed 62303 62311 := mixed_join (b:=62304) h28_29 h29_30
private theorem h27_30 : Mixed 62300 62311 := mixed_join (b:=62303) h27_28 h28_30
private theorem h24_30 : Mixed 62297 62311 := mixed_join (b:=62300) h24_27 h27_30
private theorem h30_31 : Mixed 62311 62312 := r62311
private theorem h31_32 : Mixed 62312 62323 := g62311
private theorem h32_33 : Mixed 62323 62324 := r62323
private theorem h31_33 : Mixed 62312 62324 := mixed_join (b:=62323) h31_32 h32_33
private theorem h30_33 : Mixed 62311 62324 := mixed_join (b:=62312) h30_31 h31_33
private theorem h33_34 : Mixed 62324 62327 := g62323
private theorem h34_35 : Mixed 62327 62328 := r62327
private theorem h35_36 : Mixed 62328 62347 := g62327
private theorem h34_36 : Mixed 62327 62347 := mixed_join (b:=62328) h34_35 h35_36
private theorem h33_36 : Mixed 62324 62347 := mixed_join (b:=62327) h33_34 h34_36
private theorem h30_36 : Mixed 62311 62347 := mixed_join (b:=62324) h30_33 h33_36
private theorem h24_36 : Mixed 62297 62347 := mixed_join (b:=62311) h24_30 h30_36
private theorem h36_37 : Mixed 62347 62348 := r62347
private theorem h37_38 : Mixed 62348 62351 := g62347
private theorem h38_39 : Mixed 62351 62352 := r62351
private theorem h37_39 : Mixed 62348 62352 := mixed_join (b:=62351) h37_38 h38_39
private theorem h36_39 : Mixed 62347 62352 := mixed_join (b:=62348) h36_37 h37_39
private theorem h39_40 : Mixed 62352 62383 := g62351
private theorem h40_41 : Mixed 62383 62384 := r62383
private theorem h41_42 : Mixed 62384 62401 := g62383
private theorem h40_42 : Mixed 62383 62401 := mixed_join (b:=62384) h40_41 h41_42
private theorem h39_42 : Mixed 62352 62401 := mixed_join (b:=62383) h39_40 h40_42
private theorem h36_42 : Mixed 62347 62401 := mixed_join (b:=62352) h36_39 h39_42
private theorem h42_43 : Mixed 62401 62402 := r62401
private theorem h43_44 : Mixed 62402 62417 := g62401
private theorem h44_45 : Mixed 62417 62418 := r62417
private theorem h43_45 : Mixed 62402 62418 := mixed_join (b:=62417) h43_44 h44_45
private theorem h42_45 : Mixed 62401 62418 := mixed_join (b:=62402) h42_43 h43_45
private theorem h45_46 : Mixed 62418 62423 := g62417
private theorem h46_47 : Mixed 62423 62424 := r62423
private theorem h47_48 : Mixed 62424 62459 := g62423
private theorem h46_48 : Mixed 62423 62459 := mixed_join (b:=62424) h46_47 h47_48
private theorem h45_48 : Mixed 62418 62459 := mixed_join (b:=62423) h45_46 h46_48
private theorem h42_48 : Mixed 62401 62459 := mixed_join (b:=62418) h42_45 h45_48
private theorem h36_48 : Mixed 62347 62459 := mixed_join (b:=62401) h36_42 h42_48
private theorem h24_48 : Mixed 62297 62459 := mixed_join (b:=62347) h24_36 h36_48
private theorem h0_48 : Mixed 62137 62459 := mixed_join (b:=62297) h0_24 h24_48
private theorem h48_49 : Mixed 62459 62460 := r62459
private theorem h49_50 : Mixed 62460 62467 := g62459
private theorem h50_51 : Mixed 62467 62468 := r62467
private theorem h49_51 : Mixed 62460 62468 := mixed_join (b:=62467) h49_50 h50_51
private theorem h48_51 : Mixed 62459 62468 := mixed_join (b:=62460) h48_49 h49_51
private theorem h51_52 : Mixed 62468 62473 := g62467
private theorem h52_53 : Mixed 62473 62474 := r62473
private theorem h53_54 : Mixed 62474 62477 := g62473
private theorem h52_54 : Mixed 62473 62477 := mixed_join (b:=62474) h52_53 h53_54
private theorem h51_54 : Mixed 62468 62477 := mixed_join (b:=62473) h51_52 h52_54
private theorem h48_54 : Mixed 62459 62477 := mixed_join (b:=62468) h48_51 h51_54
private theorem h54_55 : Mixed 62477 62478 := r62477
private theorem h55_56 : Mixed 62478 62483 := g62477
private theorem h56_57 : Mixed 62483 62484 := r62483
private theorem h55_57 : Mixed 62478 62484 := mixed_join (b:=62483) h55_56 h56_57
private theorem h54_57 : Mixed 62477 62484 := mixed_join (b:=62478) h54_55 h55_57
private theorem h57_58 : Mixed 62484 62497 := g62483
private theorem h58_59 : Mixed 62497 62498 := r62497
private theorem h59_60 : Mixed 62498 62501 := g62497
private theorem h58_60 : Mixed 62497 62501 := mixed_join (b:=62498) h58_59 h59_60
private theorem h57_60 : Mixed 62484 62501 := mixed_join (b:=62497) h57_58 h58_60
private theorem h54_60 : Mixed 62477 62501 := mixed_join (b:=62484) h54_57 h57_60
private theorem h48_60 : Mixed 62459 62501 := mixed_join (b:=62477) h48_54 h54_60
private theorem h60_61 : Mixed 62501 62502 := r62501
private theorem h61_62 : Mixed 62502 62507 := g62501
private theorem h62_63 : Mixed 62507 62508 := r62507
private theorem h61_63 : Mixed 62502 62508 := mixed_join (b:=62507) h61_62 h62_63
private theorem h60_63 : Mixed 62501 62508 := mixed_join (b:=62502) h60_61 h61_63
private theorem h63_64 : Mixed 62508 62533 := g62507
private theorem h64_65 : Mixed 62533 62534 := r62533
private theorem h65_66 : Mixed 62534 62539 := g62533
private theorem h64_66 : Mixed 62533 62539 := mixed_join (b:=62534) h64_65 h65_66
private theorem h63_66 : Mixed 62508 62539 := mixed_join (b:=62533) h63_64 h64_66
private theorem h60_66 : Mixed 62501 62539 := mixed_join (b:=62508) h60_63 h63_66
private theorem h66_67 : Mixed 62539 62540 := r62539
private theorem h67_68 : Mixed 62540 62549 := g62539
private theorem h68_69 : Mixed 62549 62550 := r62549
private theorem h67_69 : Mixed 62540 62550 := mixed_join (b:=62549) h67_68 h68_69
private theorem h66_69 : Mixed 62539 62550 := mixed_join (b:=62540) h66_67 h67_69
private theorem h69_70 : Mixed 62550 62563 := g62549
private theorem h70_71 : Mixed 62563 62564 := r62563
private theorem h71_72 : Mixed 62564 62581 := g62563
private theorem h70_72 : Mixed 62563 62581 := mixed_join (b:=62564) h70_71 h71_72
private theorem h69_72 : Mixed 62550 62581 := mixed_join (b:=62563) h69_70 h70_72
private theorem h66_72 : Mixed 62539 62581 := mixed_join (b:=62550) h66_69 h69_72
private theorem h60_72 : Mixed 62501 62581 := mixed_join (b:=62539) h60_66 h66_72
private theorem h48_72 : Mixed 62459 62581 := mixed_join (b:=62501) h48_60 h60_72
private theorem h72_73 : Mixed 62581 62582 := r62581
private theorem h73_74 : Mixed 62582 62591 := g62581
private theorem h74_75 : Mixed 62591 62592 := r62591
private theorem h73_75 : Mixed 62582 62592 := mixed_join (b:=62591) h73_74 h74_75
private theorem h72_75 : Mixed 62581 62592 := mixed_join (b:=62582) h72_73 h73_75
private theorem h75_76 : Mixed 62592 62597 := g62591
private theorem h76_77 : Mixed 62597 62598 := r62597
private theorem h77_78 : Mixed 62598 62603 := g62597
private theorem h76_78 : Mixed 62597 62603 := mixed_join (b:=62598) h76_77 h77_78
private theorem h75_78 : Mixed 62592 62603 := mixed_join (b:=62597) h75_76 h76_78
private theorem h72_78 : Mixed 62581 62603 := mixed_join (b:=62592) h72_75 h75_78
private theorem h78_79 : Mixed 62603 62604 := r62603
private theorem h79_80 : Mixed 62604 62617 := g62603
private theorem h80_81 : Mixed 62617 62618 := r62617
private theorem h79_81 : Mixed 62604 62618 := mixed_join (b:=62617) h79_80 h80_81
private theorem h78_81 : Mixed 62603 62618 := mixed_join (b:=62604) h78_79 h79_81
private theorem h81_82 : Mixed 62618 62627 := g62617
private theorem h82_83 : Mixed 62627 62628 := r62627
private theorem h83_84 : Mixed 62628 62633 := g62627
private theorem h82_84 : Mixed 62627 62633 := mixed_join (b:=62628) h82_83 h83_84
private theorem h81_84 : Mixed 62618 62633 := mixed_join (b:=62627) h81_82 h82_84
private theorem h78_84 : Mixed 62603 62633 := mixed_join (b:=62618) h78_81 h81_84
private theorem h72_84 : Mixed 62581 62633 := mixed_join (b:=62603) h72_78 h78_84
private theorem h84_85 : Mixed 62633 62634 := r62633
private theorem h85_86 : Mixed 62634 62639 := g62633
private theorem h86_87 : Mixed 62639 62640 := r62639
private theorem h85_87 : Mixed 62634 62640 := mixed_join (b:=62639) h85_86 h86_87
private theorem h84_87 : Mixed 62633 62640 := mixed_join (b:=62634) h84_85 h85_87
private theorem h87_88 : Mixed 62640 62653 := g62639
private theorem h88_89 : Mixed 62653 62654 := r62653
private theorem h89_90 : Mixed 62654 62659 := g62653
private theorem h88_90 : Mixed 62653 62659 := mixed_join (b:=62654) h88_89 h89_90
private theorem h87_90 : Mixed 62640 62659 := mixed_join (b:=62653) h87_88 h88_90
private theorem h84_90 : Mixed 62633 62659 := mixed_join (b:=62640) h84_87 h87_90
private theorem h90_91 : Mixed 62659 62660 := r62659
private theorem h91_92 : Mixed 62660 62683 := g62659
private theorem h92_93 : Mixed 62683 62684 := r62683
private theorem h91_93 : Mixed 62660 62684 := mixed_join (b:=62683) h91_92 h92_93
private theorem h90_93 : Mixed 62659 62684 := mixed_join (b:=62660) h90_91 h91_93
private theorem h93_94 : Mixed 62684 62687 := g62683
private theorem h94_95 : Mixed 62687 62688 := r62687
private theorem h95_96 : Mixed 62688 62701 := g62687
private theorem h94_96 : Mixed 62687 62701 := mixed_join (b:=62688) h94_95 h95_96
private theorem h93_96 : Mixed 62684 62701 := mixed_join (b:=62687) h93_94 h94_96
private theorem h90_96 : Mixed 62659 62701 := mixed_join (b:=62684) h90_93 h93_96
private theorem h84_96 : Mixed 62633 62701 := mixed_join (b:=62659) h84_90 h90_96
private theorem h72_96 : Mixed 62581 62701 := mixed_join (b:=62633) h72_84 h84_96
private theorem h48_96 : Mixed 62459 62701 := mixed_join (b:=62581) h48_72 h72_96
private theorem h0_96 : Mixed 62137 62701 := mixed_join (b:=62459) h0_48 h48_96
public theorem rows : Mixed 62137 62701 := h0_96
end ButheNumeric.Rect.RectGroup132
