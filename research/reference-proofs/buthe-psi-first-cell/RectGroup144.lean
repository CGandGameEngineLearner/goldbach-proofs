module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup144
private theorem s68581x0_1 : Sum (candidate 68581) 1 158 (-905) := checked (by decide +kernel)
private theorem p68581x0_1 : Sum (page 68581) 0 32 13425 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68581x1_2 : Sum (page 68581) 32 32 (-10812) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68581x2_3 : Sum (page 68581) 64 26 (-2181) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68581x1_3 : Sum (page 68581) 32 58 (-12993) := join (a:=32) (n:=32) (m:=26) (z:=(-10812)) (w:=(-2181)) p68581x1_2 p68581x2_3
private theorem p68581x0_3 : Sum (page 68581) 0 90 432 := join (a:=0) (n:=32) (m:=58) (z:=13425) (w:=(-12993)) p68581x0_1 p68581x1_3
private theorem r68581 : Mixed 68581 68582 := rect_one (certify (K:=158) (blocks:=90) (s:=(-905)) (t:=432) (by decide +kernel) s68581x0_1 p68581x0_3 (by decide +kernel))
private theorem g68581 : Mixed 68582 68597 := from_sparse (skip_interval (n:=15) (w:=0x10060203840e20204810d602028200602) (by decide +kernel))
private theorem s68597x0_1 : Sum (candidate 68597) 1 158 (-885) := checked (by decide +kernel)
private theorem p68597x0_1 : Sum (page 68597) 0 32 13380 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68597x1_2 : Sum (page 68597) 32 32 (-10820) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68597x2_3 : Sum (page 68597) 64 26 (-2148) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68597x1_3 : Sum (page 68597) 32 58 (-12968) := join (a:=32) (n:=32) (m:=26) (z:=(-10820)) (w:=(-2148)) p68597x1_2 p68597x2_3
private theorem p68597x0_3 : Sum (page 68597) 0 90 412 := join (a:=0) (n:=32) (m:=58) (z:=13380) (w:=(-12968)) p68597x0_1 p68597x1_3
private theorem r68597 : Mixed 68597 68598 := rect_one (certify (K:=158) (blocks:=90) (s:=(-885)) (t:=412) (by decide +kernel) s68597x0_1 p68597x0_3 (by decide +kernel))
private theorem g68597 : Mixed 68598 68611 := from_sparse (skip_interval (n:=13) (w:=0x20990ca202028103e02018216a02) (by decide +kernel))
private theorem s68611x0_1 : Sum (candidate 68611) 1 158 (-902) := checked (by decide +kernel)
private theorem p68611x0_1 : Sum (page 68611) 0 32 13470 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68611x1_2 : Sum (page 68611) 32 32 (-10873) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68611x2_3 : Sum (page 68611) 64 26 (-2168) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68611x1_3 : Sum (page 68611) 32 58 (-13041) := join (a:=32) (n:=32) (m:=26) (z:=(-10873)) (w:=(-2168)) p68611x1_2 p68611x2_3
private theorem p68611x0_3 : Sum (page 68611) 0 90 429 := join (a:=0) (n:=32) (m:=58) (z:=13470) (w:=(-13041)) p68611x0_1 p68611x1_3
private theorem r68611 : Mixed 68611 68612 := rect_one (certify (K:=158) (blocks:=90) (s:=(-902)) (t:=429) (by decide +kernel) s68611x0_1 p68611x0_3 (by decide +kernel))
private theorem g68611 : Mixed 68612 68633 := from_sparse (skip_interval (n:=21) (w:=0x8018081604068081210518080e04018087608028080604) (by decide +kernel))
private theorem s68633x0_1 : Sum (candidate 68633) 1 158 (-887) := checked (by decide +kernel)
private theorem p68633x0_1 : Sum (page 68633) 0 32 13376 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68633x1_2 : Sum (page 68633) 32 32 (-10815) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68633x2_3 : Sum (page 68633) 64 26 (-2147) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68633x1_3 : Sum (page 68633) 32 58 (-12962) := join (a:=32) (n:=32) (m:=26) (z:=(-10815)) (w:=(-2147)) p68633x1_2 p68633x2_3
private theorem p68633x0_3 : Sum (page 68633) 0 90 414 := join (a:=0) (n:=32) (m:=58) (z:=13376) (w:=(-12962)) p68633x0_1 p68633x1_3
private theorem r68633 : Mixed 68633 68634 := rect_one (certify (K:=158) (blocks:=90) (s:=(-887)) (t:=414) (by decide +kernel) s68633x0_1 p68633x0_3 (by decide +kernel))
private theorem g68633 : Mixed 68634 68639 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s68639x0_1 : Sum (candidate 68639) 1 158 (-878) := checked (by decide +kernel)
private theorem p68639x0_1 : Sum (page 68639) 0 32 13358 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68639x1_2 : Sum (page 68639) 32 32 (-10816) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68639x2_3 : Sum (page 68639) 64 26 (-2137) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68639x1_3 : Sum (page 68639) 32 58 (-12953) := join (a:=32) (n:=32) (m:=26) (z:=(-10816)) (w:=(-2137)) p68639x1_2 p68639x2_3
private theorem p68639x0_3 : Sum (page 68639) 0 90 405 := join (a:=0) (n:=32) (m:=58) (z:=13358) (w:=(-12953)) p68639x0_1 p68639x1_3
private theorem r68639 : Mixed 68639 68640 := rect_one (certify (K:=158) (blocks:=90) (s:=(-878)) (t:=405) (by decide +kernel) s68639x0_1 p68639x0_3 (by decide +kernel))
private theorem g68639 : Mixed 68640 68659 := from_sparse (skip_interval (n:=19) (w:=0x88e10018081a04058080608098080a0404808a620) (by decide +kernel))
private theorem s68659x0_1 : Sum (candidate 68659) 1 158 (-902) := checked (by decide +kernel)
private theorem p68659x0_1 : Sum (page 68659) 0 32 13426 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68659x1_2 : Sum (page 68659) 32 32 (-10818) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68659x2_3 : Sum (page 68659) 64 26 (-2179) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68659x1_3 : Sum (page 68659) 32 58 (-12997) := join (a:=32) (n:=32) (m:=26) (z:=(-10818)) (w:=(-2179)) p68659x1_2 p68659x2_3
private theorem p68659x0_3 : Sum (page 68659) 0 90 429 := join (a:=0) (n:=32) (m:=58) (z:=13426) (w:=(-12997)) p68659x0_1 p68659x1_3
private theorem r68659 : Mixed 68659 68660 := rect_one (certify (K:=158) (blocks:=90) (s:=(-902)) (t:=429) (by decide +kernel) s68659x0_1 p68659x0_3 (by decide +kernel))
private theorem g68659 : Mixed 68660 68669 := from_sparse (skip_interval (n:=9) (w:=0x4018080a08038083604) (by decide +kernel))
private theorem s68669x0_1 : Sum (candidate 68669) 1 158 (-907) := checked (by decide +kernel)
private theorem p68669x0_1 : Sum (page 68669) 0 32 13443 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68669x1_2 : Sum (page 68669) 32 32 (-10866) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68669x2_3 : Sum (page 68669) 64 26 (-2143) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68669x1_3 : Sum (page 68669) 32 58 (-13009) := join (a:=32) (n:=32) (m:=26) (z:=(-10866)) (w:=(-2143)) p68669x1_2 p68669x2_3
private theorem p68669x0_3 : Sum (page 68669) 0 90 434 := join (a:=0) (n:=32) (m:=58) (z:=13443) (w:=(-13009)) p68669x0_1 p68669x1_3
private theorem r68669 : Mixed 68669 68670 := rect_one (certify (K:=158) (blocks:=90) (s:=(-907)) (t:=434) (by decide +kernel) s68669x0_1 p68669x0_3 (by decide +kernel))
private theorem g68669 : Mixed 68670 68683 := from_sparse (skip_interval (n:=13) (w:=0x2568201202038103202019005602) (by decide +kernel))
private theorem s68683x0_1 : Sum (candidate 68683) 1 157 (-875) := checked (by decide +kernel)
private theorem p68683x0_1 : Sum (page 68683) 0 32 13395 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68683x1_2 : Sum (page 68683) 32 32 (-10811) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68683x2_3 : Sum (page 68683) 64 26 (-2179) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68683x1_3 : Sum (page 68683) 32 58 (-12990) := join (a:=32) (n:=32) (m:=26) (z:=(-10811)) (w:=(-2179)) p68683x1_2 p68683x2_3
private theorem p68683x0_3 : Sum (page 68683) 0 90 405 := join (a:=0) (n:=32) (m:=58) (z:=13395) (w:=(-12990)) p68683x0_1 p68683x1_3
private theorem r68683 : Mixed 68683 68684 := rect_one (certify (K:=157) (blocks:=90) (s:=(-875)) (t:=405) (by decide +kernel) s68683x0_1 p68683x0_3 (by decide +kernel))
private theorem g68683 : Mixed 68684 68687 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s68687x0_1 : Sum (candidate 68687) 1 157 (-891) := checked (by decide +kernel)
private theorem p68687x0_1 : Sum (page 68687) 0 32 13393 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68687x1_2 : Sum (page 68687) 32 32 (-10789) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68687x2_3 : Sum (page 68687) 64 26 (-2183) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68687x1_3 : Sum (page 68687) 32 58 (-12972) := join (a:=32) (n:=32) (m:=26) (z:=(-10789)) (w:=(-2183)) p68687x1_2 p68687x2_3
private theorem p68687x0_3 : Sum (page 68687) 0 90 421 := join (a:=0) (n:=32) (m:=58) (z:=13393) (w:=(-12972)) p68687x0_1 p68687x1_3
private theorem r68687 : Mixed 68687 68688 := rect_one (certify (K:=157) (blocks:=90) (s:=(-891)) (t:=421) (by decide +kernel) s68687x0_1 p68687x0_3 (by decide +kernel))
private theorem g68687 : Mixed 68688 68699 := from_sparse (skip_interval (n:=11) (w:=0x81208028089204018092a10) (by decide +kernel))
private theorem s68699x0_1 : Sum (candidate 68699) 1 157 (-850) := checked (by decide +kernel)
private theorem p68699x0_1 : Sum (page 68699) 0 32 13412 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68699x1_2 : Sum (page 68699) 32 32 (-10841) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68699x2_3 : Sum (page 68699) 64 26 (-2191) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68699x1_3 : Sum (page 68699) 32 58 (-13032) := join (a:=32) (n:=32) (m:=26) (z:=(-10841)) (w:=(-2191)) p68699x1_2 p68699x2_3
private theorem p68699x0_3 : Sum (page 68699) 0 90 380 := join (a:=0) (n:=32) (m:=58) (z:=13412) (w:=(-13032)) p68699x0_1 p68699x1_3
private theorem r68699 : Mixed 68699 68700 := rect_one (certify (K:=157) (blocks:=90) (s:=(-850)) (t:=380) (by decide +kernel) s68699x0_1 p68699x0_3 (by decide +kernel))
private theorem g68699 : Mixed 68700 68711 := from_sparse (skip_interval (n:=11) (w:=0x806043f8080a20018082e04) (by decide +kernel))
private theorem s68711x0_1 : Sum (candidate 68711) 1 157 (-825) := checked (by decide +kernel)
private theorem p68711x0_1 : Sum (page 68711) 0 32 13391 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68711x1_2 : Sum (page 68711) 32 32 (-10804) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68711x2_3 : Sum (page 68711) 64 26 (-2232) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68711x1_3 : Sum (page 68711) 32 58 (-13036) := join (a:=32) (n:=32) (m:=26) (z:=(-10804)) (w:=(-2232)) p68711x1_2 p68711x2_3
private theorem p68711x0_3 : Sum (page 68711) 0 90 355 := join (a:=0) (n:=32) (m:=58) (z:=13391) (w:=(-13036)) p68711x0_1 p68711x1_3
private theorem r68711 : Mixed 68711 68712 := rect_one (certify (K:=157) (blocks:=90) (s:=(-825)) (t:=355) (by decide +kernel) s68711x0_1 p68711x0_3 (by decide +kernel))
private theorem g68711 : Mixed 68712 68713 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s68713x0_1 : Sum (candidate 68713) 1 157 (-843) := checked (by decide +kernel)
private theorem p68713x0_1 : Sum (page 68713) 0 32 13372 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68713x1_2 : Sum (page 68713) 32 32 (-10781) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68713x2_3 : Sum (page 68713) 64 26 (-2218) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68713x1_3 : Sum (page 68713) 32 58 (-12999) := join (a:=32) (n:=32) (m:=26) (z:=(-10781)) (w:=(-2218)) p68713x1_2 p68713x2_3
private theorem p68713x0_3 : Sum (page 68713) 0 90 373 := join (a:=0) (n:=32) (m:=58) (z:=13372) (w:=(-12999)) p68713x0_1 p68713x1_3
private theorem r68713 : Mixed 68713 68714 := rect_one (certify (K:=157) (blocks:=90) (s:=(-843)) (t:=373) (by decide +kernel) s68713x0_1 p68713x0_3 (by decide +kernel))
private theorem g68713 : Mixed 68714 68729 := from_sparse (skip_interval (n:=15) (w:=0x2006020c8102602018400e02058103602) (by decide +kernel))
private theorem s68729x0_1 : Sum (candidate 68729) 1 157 (-859) := checked (by decide +kernel)
private theorem p68729x0_1 : Sum (page 68729) 0 32 13372 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68729x1_2 : Sum (page 68729) 32 32 (-10746) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68729x2_3 : Sum (page 68729) 64 26 (-2237) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68729x1_3 : Sum (page 68729) 32 58 (-12983) := join (a:=32) (n:=32) (m:=26) (z:=(-10746)) (w:=(-2237)) p68729x1_2 p68729x2_3
private theorem p68729x0_3 : Sum (page 68729) 0 90 389 := join (a:=0) (n:=32) (m:=58) (z:=13372) (w:=(-12983)) p68729x0_1 p68729x1_3
private theorem r68729 : Mixed 68729 68730 := rect_one (certify (K:=157) (blocks:=90) (s:=(-859)) (t:=389) (by decide +kernel) s68729x0_1 p68729x0_3 (by decide +kernel))
private theorem g68729 : Mixed 68730 68737 := from_sparse (skip_interval (n:=7) (w:=0x2000a02048101a02) (by decide +kernel))
private theorem s68737x0_1 : Sum (candidate 68737) 1 157 (-865) := checked (by decide +kernel)
private theorem p68737x0_1 : Sum (page 68737) 0 32 13351 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68737x1_2 : Sum (page 68737) 32 32 (-10696) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68737x2_3 : Sum (page 68737) 64 26 (-2260) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68737x1_3 : Sum (page 68737) 32 58 (-12956) := join (a:=32) (n:=32) (m:=26) (z:=(-10696)) (w:=(-2260)) p68737x1_2 p68737x2_3
private theorem p68737x0_3 : Sum (page 68737) 0 90 395 := join (a:=0) (n:=32) (m:=58) (z:=13351) (w:=(-12956)) p68737x0_1 p68737x1_3
private theorem r68737 : Mixed 68737 68738 := rect_one (certify (K:=157) (blocks:=90) (s:=(-865)) (t:=395) (by decide +kernel) s68737x0_1 p68737x0_3 (by decide +kernel))
private theorem g68737 : Mixed 68738 68743 := from_sparse (skip_interval (n:=5) (w:=0x21a8100602) (by decide +kernel))
private theorem s68743x0_1 : Sum (candidate 68743) 1 157 (-870) := checked (by decide +kernel)
private theorem p68743x0_1 : Sum (page 68743) 0 32 13369 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68743x1_2 : Sum (page 68743) 32 32 (-10721) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68743x2_3 : Sum (page 68743) 64 26 (-2248) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68743x1_3 : Sum (page 68743) 32 58 (-12969) := join (a:=32) (n:=32) (m:=26) (z:=(-10721)) (w:=(-2248)) p68743x1_2 p68743x2_3
private theorem p68743x0_3 : Sum (page 68743) 0 90 400 := join (a:=0) (n:=32) (m:=58) (z:=13369) (w:=(-12969)) p68743x0_1 p68743x1_3
private theorem r68743 : Mixed 68743 68744 := rect_one (certify (K:=157) (blocks:=90) (s:=(-870)) (t:=400) (by decide +kernel) s68743x0_1 p68743x0_3 (by decide +kernel))
private theorem g68743 : Mixed 68744 68749 := from_sparse (skip_interval (n:=5) (w:=0x4188080608) (by decide +kernel))
private theorem s68749x0_1 : Sum (candidate 68749) 1 157 (-823) := checked (by decide +kernel)
private theorem p68749x0_1 : Sum (page 68749) 0 32 13401 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68749x1_2 : Sum (page 68749) 32 32 (-10774) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68749x2_3 : Sum (page 68749) 64 26 (-2274) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68749x1_3 : Sum (page 68749) 32 58 (-13048) := join (a:=32) (n:=32) (m:=26) (z:=(-10774)) (w:=(-2274)) p68749x1_2 p68749x2_3
private theorem p68749x0_3 : Sum (page 68749) 0 90 353 := join (a:=0) (n:=32) (m:=58) (z:=13401) (w:=(-13048)) p68749x0_1 p68749x1_3
private theorem r68749 : Mixed 68749 68750 := rect_one (certify (K:=157) (blocks:=90) (s:=(-823)) (t:=353) (by decide +kernel) s68749x0_1 p68749x0_3 (by decide +kernel))
private theorem g68749 : Mixed 68750 68767 := from_sparse (skip_interval (n:=17) (w:=0x2028100602038203a02018100a02628401202) (by decide +kernel))
private theorem s68767x0_1 : Sum (candidate 68767) 1 157 (-809) := checked (by decide +kernel)
private theorem p68767x0_1 : Sum (page 68767) 0 32 13391 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68767x1_2 : Sum (page 68767) 32 32 (-10774) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68767x2_3 : Sum (page 68767) 64 26 (-2278) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68767x1_3 : Sum (page 68767) 32 58 (-13052) := join (a:=32) (n:=32) (m:=26) (z:=(-10774)) (w:=(-2278)) p68767x1_2 p68767x2_3
private theorem p68767x0_3 : Sum (page 68767) 0 90 339 := join (a:=0) (n:=32) (m:=58) (z:=13391) (w:=(-13052)) p68767x0_1 p68767x1_3
private theorem r68767 : Mixed 68767 68768 := rect_one (certify (K:=157) (blocks:=90) (s:=(-809)) (t:=339) (by decide +kernel) s68767x0_1 p68767x0_3 (by decide +kernel))
private theorem g68767 : Mixed 68768 68771 := from_sparse (skip_interval (n:=3) (w:=0x9e620) (by decide +kernel))
private theorem s68771x0_1 : Sum (candidate 68771) 1 157 (-787) := checked (by decide +kernel)
private theorem p68771x0_1 : Sum (page 68771) 0 32 13358 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68771x1_2 : Sum (page 68771) 32 32 (-10772) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68771x2_3 : Sum (page 68771) 64 26 (-2269) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68771x1_3 : Sum (page 68771) 32 58 (-13041) := join (a:=32) (n:=32) (m:=26) (z:=(-10772)) (w:=(-2269)) p68771x1_2 p68771x2_3
private theorem p68771x0_3 : Sum (page 68771) 0 90 317 := join (a:=0) (n:=32) (m:=58) (z:=13358) (w:=(-13041)) p68771x0_1 p68771x1_3
private theorem r68771 : Mixed 68771 68772 := rect_one (certify (K:=157) (blocks:=90) (s:=(-787)) (t:=317) (by decide +kernel) s68771x0_1 p68771x0_3 (by decide +kernel))
private theorem g68771 : Mixed 68772 68777 := from_sparse (skip_interval (n:=5) (w:=0x801808c204) (by decide +kernel))
private theorem s68777x0_1 : Sum (candidate 68777) 1 157 (-766) := checked (by decide +kernel)
private theorem p68777x0_1 : Sum (page 68777) 0 32 13386 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68777x1_2 : Sum (page 68777) 32 32 (-10793) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68777x2_3 : Sum (page 68777) 64 26 (-2297) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68777x1_3 : Sum (page 68777) 32 58 (-13090) := join (a:=32) (n:=32) (m:=26) (z:=(-10793)) (w:=(-2297)) p68777x1_2 p68777x2_3
private theorem p68777x0_3 : Sum (page 68777) 0 90 296 := join (a:=0) (n:=32) (m:=58) (z:=13386) (w:=(-13090)) p68777x0_1 p68777x1_3
private theorem r68777 : Mixed 68777 68778 := rect_one (certify (K:=157) (blocks:=90) (s:=(-766)) (t:=296) (by decide +kernel) s68777x0_1 p68777x0_3 (by decide +kernel))
private theorem g68777 : Mixed 68778 68791 := from_sparse (skip_interval (n:=13) (w:=0x203810120202840160201810da02) (by decide +kernel))
private theorem s68791x0_1 : Sum (candidate 68791) 1 157 (-779) := checked (by decide +kernel)
private theorem p68791x0_1 : Sum (page 68791) 0 32 13389 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68791x1_2 : Sum (page 68791) 32 32 (-10768) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68791x2_3 : Sum (page 68791) 64 26 (-2312) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68791x1_3 : Sum (page 68791) 32 58 (-13080) := join (a:=32) (n:=32) (m:=26) (z:=(-10768)) (w:=(-2312)) p68791x1_2 p68791x2_3
private theorem p68791x0_3 : Sum (page 68791) 0 90 309 := join (a:=0) (n:=32) (m:=58) (z:=13389) (w:=(-13080)) p68791x0_1 p68791x1_3
private theorem r68791 : Mixed 68791 68792 := rect_one (certify (K:=157) (blocks:=90) (s:=(-779)) (t:=309) (by decide +kernel) s68791x0_1 p68791x0_3 (by decide +kernel))
private theorem g68791 : Mixed 68792 68813 := from_sparse (skip_interval (n:=21) (w:=0x4018081a0829808120403808d64001808b204028080608) (by decide +kernel))
private theorem s68813x0_1 : Sum (candidate 68813) 1 157 (-777) := checked (by decide +kernel)
private theorem p68813x0_1 : Sum (page 68813) 0 32 13401 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68813x1_2 : Sum (page 68813) 32 32 (-10763) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68813x2_3 : Sum (page 68813) 64 26 (-2331) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68813x1_3 : Sum (page 68813) 32 58 (-13094) := join (a:=32) (n:=32) (m:=26) (z:=(-10763)) (w:=(-2331)) p68813x1_2 p68813x2_3
private theorem p68813x0_3 : Sum (page 68813) 0 90 307 := join (a:=0) (n:=32) (m:=58) (z:=13401) (w:=(-13094)) p68813x0_1 p68813x1_3
private theorem r68813 : Mixed 68813 68814 := rect_one (certify (K:=157) (blocks:=90) (s:=(-777)) (t:=307) (by decide +kernel) s68813x0_1 p68813x0_3 (by decide +kernel))
private theorem g68813 : Mixed 68814 68819 := from_sparse (skip_interval (n:=5) (w:=0x2018400a02) (by decide +kernel))
private theorem s68819x0_1 : Sum (candidate 68819) 1 157 (-781) := checked (by decide +kernel)
private theorem p68819x0_1 : Sum (page 68819) 0 32 13393 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68819x1_2 : Sum (page 68819) 32 32 (-10765) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68819x2_3 : Sum (page 68819) 64 26 (-2317) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68819x1_3 : Sum (page 68819) 32 58 (-13082) := join (a:=32) (n:=32) (m:=26) (z:=(-10765)) (w:=(-2317)) p68819x1_2 p68819x2_3
private theorem p68819x0_3 : Sum (page 68819) 0 90 311 := join (a:=0) (n:=32) (m:=58) (z:=13393) (w:=(-13082)) p68819x0_1 p68819x1_3
private theorem r68819 : Mixed 68819 68820 := rect_one (certify (K:=157) (blocks:=90) (s:=(-781)) (t:=311) (by decide +kernel) s68819x0_1 p68819x0_3 (by decide +kernel))
private theorem g68819 : Mixed 68820 68821 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s68821x0_1 : Sum (candidate 68821) 1 157 (-787) := checked (by decide +kernel)
private theorem p68821x0_1 : Sum (page 68821) 0 32 13396 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68821x1_2 : Sum (page 68821) 32 32 (-10769) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68821x2_3 : Sum (page 68821) 64 26 (-2310) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68821x1_3 : Sum (page 68821) 32 58 (-13079) := join (a:=32) (n:=32) (m:=26) (z:=(-10769)) (w:=(-2310)) p68821x1_2 p68821x2_3
private theorem p68821x0_3 : Sum (page 68821) 0 90 317 := join (a:=0) (n:=32) (m:=58) (z:=13396) (w:=(-13079)) p68821x0_1 p68821x1_3
private theorem r68821 : Mixed 68821 68822 := rect_one (certify (K:=157) (blocks:=90) (s:=(-787)) (t:=317) (by decide +kernel) s68821x0_1 p68821x0_3 (by decide +kernel))
private theorem g68821 : Mixed 68822 68863 := from_sparse (skip_interval (n:=41) (w:=0x2068101202128200a02018103e023c8400602028105602048202e02098100602088800e020181016020c8203602) (by decide +kernel))
private theorem s68863x0_1 : Sum (candidate 68863) 1 157 (-774) := checked (by decide +kernel)
private theorem p68863x0_1 : Sum (page 68863) 0 32 13343 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68863x1_2 : Sum (page 68863) 32 32 (-10780) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68863x2_3 : Sum (page 68863) 64 26 (-2259) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68863x1_3 : Sum (page 68863) 32 58 (-13039) := join (a:=32) (n:=32) (m:=26) (z:=(-10780)) (w:=(-2259)) p68863x1_2 p68863x2_3
private theorem p68863x0_3 : Sum (page 68863) 0 90 304 := join (a:=0) (n:=32) (m:=58) (z:=13343) (w:=(-13039)) p68863x0_1 p68863x1_3
private theorem r68863 : Mixed 68863 68864 := rect_one (certify (K:=157) (blocks:=90) (s:=(-774)) (t:=304) (by decide +kernel) s68863x0_1 p68863x0_3 (by decide +kernel))
private theorem g68863 : Mixed 68864 68879 := from_sparse (skip_interval (n:=15) (w:=0x836043e8080e08018087a04088080700) (by decide +kernel))
private theorem s68879x0_1 : Sum (candidate 68879) 1 157 (-777) := checked (by decide +kernel)
private theorem p68879x0_1 : Sum (page 68879) 0 32 13344 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68879x1_2 : Sum (page 68879) 32 32 (-10831) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68879x2_3 : Sum (page 68879) 64 26 (-2206) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68879x1_3 : Sum (page 68879) 32 58 (-13037) := join (a:=32) (n:=32) (m:=26) (z:=(-10831)) (w:=(-2206)) p68879x1_2 p68879x2_3
private theorem p68879x0_3 : Sum (page 68879) 0 90 307 := join (a:=0) (n:=32) (m:=58) (z:=13344) (w:=(-13037)) p68879x0_1 p68879x1_3
private theorem r68879 : Mixed 68879 68880 := rect_one (certify (K:=157) (blocks:=90) (s:=(-777)) (t:=307) (by decide +kernel) s68879x0_1 p68879x0_3 (by decide +kernel))
private theorem g68879 : Mixed 68880 68881 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s68881x0_1 : Sum (candidate 68881) 1 157 (-769) := checked (by decide +kernel)
private theorem p68881x0_1 : Sum (page 68881) 0 32 13355 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68881x1_2 : Sum (page 68881) 32 32 (-10852) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68881x2_3 : Sum (page 68881) 64 26 (-2204) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68881x1_3 : Sum (page 68881) 32 58 (-13056) := join (a:=32) (n:=32) (m:=26) (z:=(-10852)) (w:=(-2204)) p68881x1_2 p68881x2_3
private theorem p68881x0_3 : Sum (page 68881) 0 90 299 := join (a:=0) (n:=32) (m:=58) (z:=13355) (w:=(-13056)) p68881x0_1 p68881x1_3
private theorem r68881 : Mixed 68881 68882 := rect_one (certify (K:=157) (blocks:=90) (s:=(-769)) (t:=299) (by decide +kernel) s68881x0_1 p68881x0_3 (by decide +kernel))
private theorem g68881 : Mixed 68882 68891 := from_sparse (skip_interval (n:=9) (w:=0x2018200e02028100602) (by decide +kernel))
private theorem s68891x0_1 : Sum (candidate 68891) 1 157 (-763) := checked (by decide +kernel)
private theorem p68891x0_1 : Sum (page 68891) 0 32 13373 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68891x1_2 : Sum (page 68891) 32 32 (-10869) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68891x2_3 : Sum (page 68891) 64 26 (-2211) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68891x1_3 : Sum (page 68891) 32 58 (-13080) := join (a:=32) (n:=32) (m:=26) (z:=(-10869)) (w:=(-2211)) p68891x1_2 p68891x2_3
private theorem p68891x0_3 : Sum (page 68891) 0 90 293 := join (a:=0) (n:=32) (m:=58) (z:=13373) (w:=(-13080)) p68891x0_1 p68891x1_3
private theorem r68891 : Mixed 68891 68892 := rect_one (certify (K:=157) (blocks:=90) (s:=(-763)) (t:=293) (by decide +kernel) s68891x0_1 p68891x0_3 (by decide +kernel))
private theorem g68891 : Mixed 68892 68897 := from_sparse (skip_interval (n:=5) (w:=0x20048081604) (by decide +kernel))
private theorem s68897x0_1 : Sum (candidate 68897) 1 157 (-809) := checked (by decide +kernel)
private theorem p68897x0_1 : Sum (page 68897) 0 32 13357 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68897x1_2 : Sum (page 68897) 32 32 (-10824) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68897x2_3 : Sum (page 68897) 64 26 (-2194) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68897x1_3 : Sum (page 68897) 32 58 (-13018) := join (a:=32) (n:=32) (m:=26) (z:=(-10824)) (w:=(-2194)) p68897x1_2 p68897x2_3
private theorem p68897x0_3 : Sum (page 68897) 0 90 339 := join (a:=0) (n:=32) (m:=58) (z:=13357) (w:=(-13018)) p68897x0_1 p68897x1_3
private theorem r68897 : Mixed 68897 68898 := rect_one (certify (K:=157) (blocks:=90) (s:=(-809)) (t:=339) (by decide +kernel) s68897x0_1 p68897x0_3 (by decide +kernel))
private theorem g68897 : Mixed 68898 68899 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s68899x0_1 : Sum (candidate 68899) 1 157 (-809) := checked (by decide +kernel)
private theorem p68899x0_1 : Sum (page 68899) 0 32 13362 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68899x1_2 : Sum (page 68899) 32 32 (-10831) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68899x2_3 : Sum (page 68899) 64 26 (-2192) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68899x1_3 : Sum (page 68899) 32 58 (-13023) := join (a:=32) (n:=32) (m:=26) (z:=(-10831)) (w:=(-2192)) p68899x1_2 p68899x2_3
private theorem p68899x0_3 : Sum (page 68899) 0 90 339 := join (a:=0) (n:=32) (m:=58) (z:=13362) (w:=(-13023)) p68899x0_1 p68899x1_3
private theorem r68899 : Mixed 68899 68900 := rect_one (certify (K:=157) (blocks:=90) (s:=(-809)) (t:=339) (by decide +kernel) s68899x0_1 p68899x0_3 (by decide +kernel))
private theorem g68899 : Mixed 68900 68903 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s68903x0_1 : Sum (candidate 68903) 1 157 (-812) := checked (by decide +kernel)
private theorem p68903x0_1 : Sum (page 68903) 0 32 13365 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68903x1_2 : Sum (page 68903) 32 32 (-10818) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68903x2_3 : Sum (page 68903) 64 26 (-2205) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68903x1_3 : Sum (page 68903) 32 58 (-13023) := join (a:=32) (n:=32) (m:=26) (z:=(-10818)) (w:=(-2205)) p68903x1_2 p68903x2_3
private theorem p68903x0_3 : Sum (page 68903) 0 90 342 := join (a:=0) (n:=32) (m:=58) (z:=13365) (w:=(-13023)) p68903x0_1 p68903x1_3
private theorem r68903 : Mixed 68903 68904 := rect_one (certify (K:=157) (blocks:=90) (s:=(-812)) (t:=342) (by decide +kernel) s68903x0_1 p68903x0_3 (by decide +kernel))
private theorem g68903 : Mixed 68904 68909 := from_sparse (skip_interval (n:=5) (w:=0x4018080a08) (by decide +kernel))
private theorem s68909x0_1 : Sum (candidate 68909) 1 157 (-826) := checked (by decide +kernel)
private theorem p68909x0_1 : Sum (page 68909) 0 32 13372 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68909x1_2 : Sum (page 68909) 32 32 (-10815) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68909x2_3 : Sum (page 68909) 64 26 (-2201) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68909x1_3 : Sum (page 68909) 32 58 (-13016) := join (a:=32) (n:=32) (m:=26) (z:=(-10815)) (w:=(-2201)) p68909x1_2 p68909x2_3
private theorem p68909x0_3 : Sum (page 68909) 0 90 356 := join (a:=0) (n:=32) (m:=58) (z:=13372) (w:=(-13016)) p68909x0_1 p68909x1_3
private theorem r68909 : Mixed 68909 68910 := rect_one (certify (K:=157) (blocks:=90) (s:=(-826)) (t:=356) (by decide +kernel) s68909x0_1 p68909x0_3 (by decide +kernel))
private theorem g68909 : Mixed 68910 68917 := from_sparse (skip_interval (n:=7) (w:=0x100a02048411202) (by decide +kernel))
private theorem s68917x0_1 : Sum (candidate 68917) 1 157 (-829) := checked (by decide +kernel)
private theorem p68917x0_1 : Sum (page 68917) 0 32 13344 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68917x1_2 : Sum (page 68917) 32 32 (-10801) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68917x2_3 : Sum (page 68917) 64 26 (-2184) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68917x1_3 : Sum (page 68917) 32 58 (-12985) := join (a:=32) (n:=32) (m:=26) (z:=(-10801)) (w:=(-2184)) p68917x1_2 p68917x2_3
private theorem p68917x0_3 : Sum (page 68917) 0 90 359 := join (a:=0) (n:=32) (m:=58) (z:=13344) (w:=(-12985)) p68917x0_1 p68917x1_3
private theorem r68917 : Mixed 68917 68918 := rect_one (certify (K:=157) (blocks:=90) (s:=(-829)) (t:=359) (by decide +kernel) s68917x0_1 p68917x0_3 (by decide +kernel))
private theorem g68917 : Mixed 68918 68921 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s68921x0_1 : Sum (candidate 68921) 1 157 (-849) := checked (by decide +kernel)
private theorem p68921x0_1 : Sum (page 68921) 0 32 13347 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68921x1_2 : Sum (page 68921) 32 32 (-10775) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68921x2_3 : Sum (page 68921) 64 26 (-2193) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68921x1_3 : Sum (page 68921) 32 58 (-12968) := join (a:=32) (n:=32) (m:=26) (z:=(-10775)) (w:=(-2193)) p68921x1_2 p68921x2_3
private theorem p68921x0_3 : Sum (page 68921) 0 90 379 := join (a:=0) (n:=32) (m:=58) (z:=13347) (w:=(-12968)) p68921x0_1 p68921x1_3
private theorem r68921 : Mixed 68921 68922 := rect_one (certify (K:=157) (blocks:=90) (s:=(-849)) (t:=379) (by decide +kernel) s68921x0_1 p68921x0_3 (by decide +kernel))
private theorem g68921 : Mixed 68922 68927 := from_sparse (skip_interval (n:=5) (w:=0x2018113a02) (by decide +kernel))
private theorem s68927x0_1 : Sum (candidate 68927) 1 157 (-843) := checked (by decide +kernel)
private theorem p68927x0_1 : Sum (page 68927) 0 32 13338 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68927x1_2 : Sum (page 68927) 32 32 (-10782) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68927x2_3 : Sum (page 68927) 64 26 (-2183) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68927x1_3 : Sum (page 68927) 32 58 (-12965) := join (a:=32) (n:=32) (m:=26) (z:=(-10782)) (w:=(-2183)) p68927x1_2 p68927x2_3
private theorem p68927x0_3 : Sum (page 68927) 0 90 373 := join (a:=0) (n:=32) (m:=58) (z:=13338) (w:=(-12965)) p68927x0_1 p68927x1_3
private theorem r68927 : Mixed 68927 68928 := rect_one (certify (K:=157) (blocks:=90) (s:=(-843)) (t:=373) (by decide +kernel) s68927x0_1 p68927x0_3 (by decide +kernel))
private theorem g68927 : Mixed 68928 68947 := from_sparse (skip_interval (n:=19) (w:=0x80a10018088e04068080608028083a04288080e40) (by decide +kernel))
private theorem s68947x0_1 : Sum (candidate 68947) 1 157 (-904) := checked (by decide +kernel)
private theorem p68947x0_1 : Sum (page 68947) 0 32 13343 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68947x1_2 : Sum (page 68947) 32 32 (-10773) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68947x2_3 : Sum (page 68947) 64 26 (-2136) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68947x1_3 : Sum (page 68947) 32 58 (-12909) := join (a:=32) (n:=32) (m:=26) (z:=(-10773)) (w:=(-2136)) p68947x1_2 p68947x2_3
private theorem p68947x0_3 : Sum (page 68947) 0 90 434 := join (a:=0) (n:=32) (m:=58) (z:=13343) (w:=(-12909)) p68947x0_1 p68947x1_3
private theorem r68947 : Mixed 68947 68948 := rect_one (certify (K:=157) (blocks:=90) (s:=(-904)) (t:=434) (by decide +kernel) s68947x0_1 p68947x0_3 (by decide +kernel))
private theorem g68947 : Mixed 68948 68963 := from_sparse (skip_interval (n:=15) (w:=0x80620058080e04018086a085f8081204) (by decide +kernel))
private theorem s68963x0_1 : Sum (candidate 68963) 1 157 (-939) := checked (by decide +kernel)
private theorem p68963x0_1 : Sum (page 68963) 0 32 13382 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68963x1_2 : Sum (page 68963) 32 32 (-10772) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68963x2_3 : Sum (page 68963) 64 26 (-2141) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68963x1_3 : Sum (page 68963) 32 58 (-12913) := join (a:=32) (n:=32) (m:=26) (z:=(-10772)) (w:=(-2141)) p68963x1_2 p68963x2_3
private theorem p68963x0_3 : Sum (page 68963) 0 90 469 := join (a:=0) (n:=32) (m:=58) (z:=13382) (w:=(-12913)) p68963x0_1 p68963x1_3
private theorem r68963 : Mixed 68963 68964 := rect_one (certify (K:=157) (blocks:=90) (s:=(-939)) (t:=469) (by decide +kernel) s68963x0_1 p68963x0_3 (by decide +kernel))
private theorem g68963 : Mixed 68964 68993 := from_sparse (skip_interval (n:=29) (w:=0x800180826044a8083608328081604018082e100c8080604038082208048080a04) (by decide +kernel))
private theorem s68993x0_1 : Sum (candidate 68993) 1 157 (-898) := checked (by decide +kernel)
private theorem p68993x0_1 : Sum (page 68993) 0 32 13317 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68993x1_2 : Sum (page 68993) 32 32 (-10684) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68993x2_3 : Sum (page 68993) 64 26 (-2205) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p68993x1_3 : Sum (page 68993) 32 58 (-12889) := join (a:=32) (n:=32) (m:=26) (z:=(-10684)) (w:=(-2205)) p68993x1_2 p68993x2_3
private theorem p68993x0_3 : Sum (page 68993) 0 90 428 := join (a:=0) (n:=32) (m:=58) (z:=13317) (w:=(-12889)) p68993x0_1 p68993x1_3
private theorem r68993 : Mixed 68993 68994 := rect_one (certify (K:=157) (blocks:=90) (s:=(-898)) (t:=428) (by decide +kernel) s68993x0_1 p68993x0_3 (by decide +kernel))
private theorem g68993 : Mixed 68994 69001 := from_sparse (skip_interval (n:=7) (w:=0x200e02018100a02) (by decide +kernel))
private theorem s69001x0_1 : Sum (candidate 69001) 1 157 (-918) := checked (by decide +kernel)
private theorem p69001x0_1 : Sum (page 69001) 0 32 13289 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p69001x1_2 : Sum (page 69001) 32 32 (-10661) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p69001x2_3 : Sum (page 69001) 64 26 (-2180) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p69001x1_3 : Sum (page 69001) 32 58 (-12841) := join (a:=32) (n:=32) (m:=26) (z:=(-10661)) (w:=(-2180)) p69001x1_2 p69001x2_3
private theorem p69001x0_3 : Sum (page 69001) 0 90 448 := join (a:=0) (n:=32) (m:=58) (z:=13289) (w:=(-12841)) p69001x0_1 p69001x1_3
private theorem r69001 : Mixed 69001 69002 := rect_one (certify (K:=157) (blocks:=90) (s:=(-918)) (t:=448) (by decide +kernel) s69001x0_1 p69001x0_3 (by decide +kernel))
private theorem g69001 : Mixed 69002 69011 := from_sparse (skip_interval (n:=9) (w:=0x2018412e02028101202) (by decide +kernel))
private theorem s69011x0_1 : Sum (candidate 69011) 1 157 (-895) := checked (by decide +kernel)
private theorem p69011x0_1 : Sum (page 69011) 0 32 13287 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p69011x1_2 : Sum (page 69011) 32 32 (-10661) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p69011x2_3 : Sum (page 69011) 64 26 (-2201) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p69011x1_3 : Sum (page 69011) 32 58 (-12862) := join (a:=32) (n:=32) (m:=26) (z:=(-10661)) (w:=(-2201)) p69011x1_2 p69011x2_3
private theorem p69011x0_3 : Sum (page 69011) 0 90 425 := join (a:=0) (n:=32) (m:=58) (z:=13287) (w:=(-12862)) p69011x0_1 p69011x1_3
private theorem r69011 : Mixed 69011 69012 := rect_one (certify (K:=157) (blocks:=90) (s:=(-895)) (t:=425) (by decide +kernel) s69011x0_1 p69011x0_3 (by decide +kernel))
private theorem g69011 : Mixed 69012 69019 := from_sparse (skip_interval (n:=7) (w:=0x81a08018080e04) (by decide +kernel))
private theorem s69019x0_1 : Sum (candidate 69019) 1 157 (-909) := checked (by decide +kernel)
private theorem p69019x0_1 : Sum (page 69019) 0 32 13301 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p69019x1_2 : Sum (page 69019) 32 32 (-10660) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p69019x2_3 : Sum (page 69019) 64 26 (-2202) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p69019x1_3 : Sum (page 69019) 32 58 (-12862) := join (a:=32) (n:=32) (m:=26) (z:=(-10660)) (w:=(-2202)) p69019x1_2 p69019x2_3
private theorem p69019x0_3 : Sum (page 69019) 0 90 439 := join (a:=0) (n:=32) (m:=58) (z:=13301) (w:=(-12862)) p69019x0_1 p69019x1_3
private theorem r69019 : Mixed 69019 69020 := rect_one (certify (K:=157) (blocks:=90) (s:=(-909)) (t:=439) (by decide +kernel) s69019x0_1 p69019x0_3 (by decide +kernel))
private theorem g69019 : Mixed 69020 69029 := from_sparse (skip_interval (n:=9) (w:=0x40180832200b8081204) (by decide +kernel))
private theorem s69029x0_1 : Sum (candidate 69029) 1 157 (-905) := checked (by decide +kernel)
private theorem p69029x0_1 : Sum (page 69029) 0 32 13326 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p69029x1_2 : Sum (page 69029) 32 32 (-10691) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p69029x2_3 : Sum (page 69029) 64 26 (-2200) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p69029x1_3 : Sum (page 69029) 32 58 (-12891) := join (a:=32) (n:=32) (m:=26) (z:=(-10691)) (w:=(-2200)) p69029x1_2 p69029x2_3
private theorem p69029x0_3 : Sum (page 69029) 0 90 435 := join (a:=0) (n:=32) (m:=58) (z:=13326) (w:=(-12891)) p69029x0_1 p69029x1_3
private theorem r69029 : Mixed 69029 69030 := rect_one (certify (K:=157) (blocks:=90) (s:=(-905)) (t:=435) (by decide +kernel) s69029x0_1 p69029x0_3 (by decide +kernel))
private theorem g69029 : Mixed 69030 69031 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s69031x0_1 : Sum (candidate 69031) 1 157 (-878) := checked (by decide +kernel)
private theorem p69031x0_1 : Sum (page 69031) 0 32 13302 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p69031x1_2 : Sum (page 69031) 32 32 (-10694) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p69031x2_3 : Sum (page 69031) 64 26 (-2200) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p69031x1_3 : Sum (page 69031) 32 58 (-12894) := join (a:=32) (n:=32) (m:=26) (z:=(-10694)) (w:=(-2200)) p69031x1_2 p69031x2_3
private theorem p69031x0_3 : Sum (page 69031) 0 90 408 := join (a:=0) (n:=32) (m:=58) (z:=13302) (w:=(-12894)) p69031x0_1 p69031x1_3
private theorem r69031 : Mixed 69031 69032 := rect_one (certify (K:=157) (blocks:=90) (s:=(-878)) (t:=408) (by decide +kernel) s69031x0_1 p69031x0_3 (by decide +kernel))
private theorem g69031 : Mixed 69032 69061 := from_sparse (skip_interval (n:=29) (w:=0x41a8081240028098e04018083a080580806040680862100d8082204028080608) (by decide +kernel))
private theorem s69061x0_1 : Sum (candidate 69061) 1 157 (-863) := checked (by decide +kernel)
private theorem p69061x0_1 : Sum (page 69061) 0 32 13357 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p69061x1_2 : Sum (page 69061) 32 32 (-10795) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p69061x2_3 : Sum (page 69061) 64 26 (-2169) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p69061x1_3 : Sum (page 69061) 32 58 (-12964) := join (a:=32) (n:=32) (m:=26) (z:=(-10795)) (w:=(-2169)) p69061x1_2 p69061x2_3
private theorem p69061x0_3 : Sum (page 69061) 0 90 393 := join (a:=0) (n:=32) (m:=58) (z:=13357) (w:=(-12964)) p69061x0_1 p69061x1_3
private theorem r69061 : Mixed 69061 69062 := rect_one (certify (K:=157) (blocks:=90) (s:=(-863)) (t:=393) (by decide +kernel) s69061x0_1 p69061x0_3 (by decide +kernel))
private theorem g69061 : Mixed 69062 69067 := from_sparse (skip_interval (n:=5) (w:=0x2028200602) (by decide +kernel))
private theorem s69067x0_1 : Sum (candidate 69067) 1 157 (-862) := checked (by decide +kernel)
private theorem p69067x0_1 : Sum (page 69067) 0 32 13370 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p69067x1_2 : Sum (page 69067) 32 32 (-10787) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p69067x2_3 : Sum (page 69067) 64 26 (-2191) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p69067x1_3 : Sum (page 69067) 32 58 (-12978) := join (a:=32) (n:=32) (m:=26) (z:=(-10787)) (w:=(-2191)) p69067x1_2 p69067x2_3
private theorem p69067x0_3 : Sum (page 69067) 0 90 392 := join (a:=0) (n:=32) (m:=58) (z:=13370) (w:=(-12978)) p69067x0_1 p69067x1_3
private theorem r69067 : Mixed 69067 69068 := rect_one (certify (K:=157) (blocks:=90) (s:=(-862)) (t:=392) (by decide +kernel) s69067x0_1 p69067x0_3 (by decide +kernel))
private theorem g69067 : Mixed 69068 69073 := from_sparse (skip_interval (n:=5) (w:=0x10778080604) (by decide +kernel))
private theorem s69073x0_1 : Sum (candidate 69073) 1 157 (-797) := checked (by decide +kernel)
private theorem p69073x0_1 : Sum (page 69073) 0 32 13359 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p69073x1_2 : Sum (page 69073) 32 32 (-10828) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p69073x2_3 : Sum (page 69073) 64 26 (-2204) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p69073x1_3 : Sum (page 69073) 32 58 (-13032) := join (a:=32) (n:=32) (m:=26) (z:=(-10828)) (w:=(-2204)) p69073x1_2 p69073x2_3
private theorem p69073x0_3 : Sum (page 69073) 0 90 327 := join (a:=0) (n:=32) (m:=58) (z:=13359) (w:=(-13032)) p69073x0_1 p69073x1_3
private theorem r69073 : Mixed 69073 69074 := rect_one (certify (K:=157) (blocks:=90) (s:=(-797)) (t:=327) (by decide +kernel) s69073x0_1 p69073x0_3 (by decide +kernel))
private theorem g69073 : Mixed 69074 69109 := from_sparse (skip_interval (n:=35) (w:=0x103a02018402602158100602038200a0228810f2021d8800602028100e02018204a02218101202) (by decide +kernel))
private theorem s69109x0_1 : Sum (candidate 69109) 1 157 (-782) := checked (by decide +kernel)
private theorem p69109x0_1 : Sum (page 69109) 0 32 13295 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p69109x1_2 : Sum (page 69109) 32 32 (-10749) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p69109x2_3 : Sum (page 69109) 64 26 (-2234) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p69109x1_3 : Sum (page 69109) 32 58 (-12983) := join (a:=32) (n:=32) (m:=26) (z:=(-10749)) (w:=(-2234)) p69109x1_2 p69109x2_3
private theorem p69109x0_3 : Sum (page 69109) 0 90 312 := join (a:=0) (n:=32) (m:=58) (z:=13295) (w:=(-12983)) p69109x0_1 p69109x1_3
private theorem r69109 : Mixed 69109 69110 := rect_one (certify (K:=157) (blocks:=90) (s:=(-782)) (t:=312) (by decide +kernel) s69109x0_1 p69109x0_3 (by decide +kernel))
private theorem g69109 : Mixed 69110 69119 := from_sparse (skip_interval (n:=9) (w:=0x2018100a02058201202) (by decide +kernel))
private theorem s69119x0_1 : Sum (candidate 69119) 1 156 (-755) := checked (by decide +kernel)
private theorem p69119x0_1 : Sum (page 69119) 0 32 13268 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p69119x1_2 : Sum (page 69119) 32 32 (-10737) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p69119x2_3 : Sum (page 69119) 64 26 (-2243) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p69119x1_3 : Sum (page 69119) 32 58 (-12980) := join (a:=32) (n:=32) (m:=26) (z:=(-10737)) (w:=(-2243)) p69119x1_2 p69119x2_3
private theorem p69119x0_3 : Sum (page 69119) 0 90 288 := join (a:=0) (n:=32) (m:=58) (z:=13268) (w:=(-12980)) p69119x0_1 p69119x1_3
private theorem r69119 : Mixed 69119 69120 := rect_one (certify (K:=156) (blocks:=90) (s:=(-755)) (t:=288) (by decide +kernel) s69119x0_1 p69119x0_3 (by decide +kernel))
private theorem g69119 : Mixed 69120 69127 := from_sparse (skip_interval (n:=7) (w:=0x8fa04018095287) (by decide +kernel))
private theorem s69127x0_1 : Sum (candidate 69127) 1 156 (-732) := checked (by decide +kernel)
private theorem p69127x0_1 : Sum (page 69127) 0 32 13253 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p69127x1_2 : Sum (page 69127) 32 32 (-10756) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p69127x2_3 : Sum (page 69127) 64 26 (-2232) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p69127x1_3 : Sum (page 69127) 32 58 (-12988) := join (a:=32) (n:=32) (m:=26) (z:=(-10756)) (w:=(-2232)) p69127x1_2 p69127x2_3
private theorem p69127x0_3 : Sum (page 69127) 0 90 265 := join (a:=0) (n:=32) (m:=58) (z:=13253) (w:=(-12988)) p69127x0_1 p69127x1_3
private theorem r69127 : Mixed 69127 69128 := rect_one (certify (K:=156) (blocks:=90) (s:=(-732)) (t:=265) (by decide +kernel) s69127x0_1 p69127x0_3 (by decide +kernel))
private theorem g69127 : Mixed 69128 69143 := from_sparse (skip_interval (n:=15) (w:=0x80604188085e100180a0204248081208) (by decide +kernel))
private theorem h0_1 : Mixed 68581 68582 := r68581
private theorem h1_2 : Mixed 68582 68597 := g68581
private theorem h2_3 : Mixed 68597 68598 := r68597
private theorem h1_3 : Mixed 68582 68598 := mixed_join (b:=68597) h1_2 h2_3
private theorem h0_3 : Mixed 68581 68598 := mixed_join (b:=68582) h0_1 h1_3
private theorem h3_4 : Mixed 68598 68611 := g68597
private theorem h4_5 : Mixed 68611 68612 := r68611
private theorem h5_6 : Mixed 68612 68633 := g68611
private theorem h4_6 : Mixed 68611 68633 := mixed_join (b:=68612) h4_5 h5_6
private theorem h3_6 : Mixed 68598 68633 := mixed_join (b:=68611) h3_4 h4_6
private theorem h0_6 : Mixed 68581 68633 := mixed_join (b:=68598) h0_3 h3_6
private theorem h6_7 : Mixed 68633 68634 := r68633
private theorem h7_8 : Mixed 68634 68639 := g68633
private theorem h8_9 : Mixed 68639 68640 := r68639
private theorem h7_9 : Mixed 68634 68640 := mixed_join (b:=68639) h7_8 h8_9
private theorem h6_9 : Mixed 68633 68640 := mixed_join (b:=68634) h6_7 h7_9
private theorem h9_10 : Mixed 68640 68659 := g68639
private theorem h10_11 : Mixed 68659 68660 := r68659
private theorem h11_12 : Mixed 68660 68669 := g68659
private theorem h10_12 : Mixed 68659 68669 := mixed_join (b:=68660) h10_11 h11_12
private theorem h9_12 : Mixed 68640 68669 := mixed_join (b:=68659) h9_10 h10_12
private theorem h6_12 : Mixed 68633 68669 := mixed_join (b:=68640) h6_9 h9_12
private theorem h0_12 : Mixed 68581 68669 := mixed_join (b:=68633) h0_6 h6_12
private theorem h12_13 : Mixed 68669 68670 := r68669
private theorem h13_14 : Mixed 68670 68683 := g68669
private theorem h14_15 : Mixed 68683 68684 := r68683
private theorem h13_15 : Mixed 68670 68684 := mixed_join (b:=68683) h13_14 h14_15
private theorem h12_15 : Mixed 68669 68684 := mixed_join (b:=68670) h12_13 h13_15
private theorem h15_16 : Mixed 68684 68687 := g68683
private theorem h16_17 : Mixed 68687 68688 := r68687
private theorem h17_18 : Mixed 68688 68699 := g68687
private theorem h16_18 : Mixed 68687 68699 := mixed_join (b:=68688) h16_17 h17_18
private theorem h15_18 : Mixed 68684 68699 := mixed_join (b:=68687) h15_16 h16_18
private theorem h12_18 : Mixed 68669 68699 := mixed_join (b:=68684) h12_15 h15_18
private theorem h18_19 : Mixed 68699 68700 := r68699
private theorem h19_20 : Mixed 68700 68711 := g68699
private theorem h20_21 : Mixed 68711 68712 := r68711
private theorem h19_21 : Mixed 68700 68712 := mixed_join (b:=68711) h19_20 h20_21
private theorem h18_21 : Mixed 68699 68712 := mixed_join (b:=68700) h18_19 h19_21
private theorem h21_22 : Mixed 68712 68713 := g68711
private theorem h22_23 : Mixed 68713 68714 := r68713
private theorem h23_24 : Mixed 68714 68729 := g68713
private theorem h22_24 : Mixed 68713 68729 := mixed_join (b:=68714) h22_23 h23_24
private theorem h21_24 : Mixed 68712 68729 := mixed_join (b:=68713) h21_22 h22_24
private theorem h18_24 : Mixed 68699 68729 := mixed_join (b:=68712) h18_21 h21_24
private theorem h12_24 : Mixed 68669 68729 := mixed_join (b:=68699) h12_18 h18_24
private theorem h0_24 : Mixed 68581 68729 := mixed_join (b:=68669) h0_12 h12_24
private theorem h24_25 : Mixed 68729 68730 := r68729
private theorem h25_26 : Mixed 68730 68737 := g68729
private theorem h26_27 : Mixed 68737 68738 := r68737
private theorem h25_27 : Mixed 68730 68738 := mixed_join (b:=68737) h25_26 h26_27
private theorem h24_27 : Mixed 68729 68738 := mixed_join (b:=68730) h24_25 h25_27
private theorem h27_28 : Mixed 68738 68743 := g68737
private theorem h28_29 : Mixed 68743 68744 := r68743
private theorem h29_30 : Mixed 68744 68749 := g68743
private theorem h28_30 : Mixed 68743 68749 := mixed_join (b:=68744) h28_29 h29_30
private theorem h27_30 : Mixed 68738 68749 := mixed_join (b:=68743) h27_28 h28_30
private theorem h24_30 : Mixed 68729 68749 := mixed_join (b:=68738) h24_27 h27_30
private theorem h30_31 : Mixed 68749 68750 := r68749
private theorem h31_32 : Mixed 68750 68767 := g68749
private theorem h32_33 : Mixed 68767 68768 := r68767
private theorem h31_33 : Mixed 68750 68768 := mixed_join (b:=68767) h31_32 h32_33
private theorem h30_33 : Mixed 68749 68768 := mixed_join (b:=68750) h30_31 h31_33
private theorem h33_34 : Mixed 68768 68771 := g68767
private theorem h34_35 : Mixed 68771 68772 := r68771
private theorem h35_36 : Mixed 68772 68777 := g68771
private theorem h34_36 : Mixed 68771 68777 := mixed_join (b:=68772) h34_35 h35_36
private theorem h33_36 : Mixed 68768 68777 := mixed_join (b:=68771) h33_34 h34_36
private theorem h30_36 : Mixed 68749 68777 := mixed_join (b:=68768) h30_33 h33_36
private theorem h24_36 : Mixed 68729 68777 := mixed_join (b:=68749) h24_30 h30_36
private theorem h36_37 : Mixed 68777 68778 := r68777
private theorem h37_38 : Mixed 68778 68791 := g68777
private theorem h38_39 : Mixed 68791 68792 := r68791
private theorem h37_39 : Mixed 68778 68792 := mixed_join (b:=68791) h37_38 h38_39
private theorem h36_39 : Mixed 68777 68792 := mixed_join (b:=68778) h36_37 h37_39
private theorem h39_40 : Mixed 68792 68813 := g68791
private theorem h40_41 : Mixed 68813 68814 := r68813
private theorem h41_42 : Mixed 68814 68819 := g68813
private theorem h40_42 : Mixed 68813 68819 := mixed_join (b:=68814) h40_41 h41_42
private theorem h39_42 : Mixed 68792 68819 := mixed_join (b:=68813) h39_40 h40_42
private theorem h36_42 : Mixed 68777 68819 := mixed_join (b:=68792) h36_39 h39_42
private theorem h42_43 : Mixed 68819 68820 := r68819
private theorem h43_44 : Mixed 68820 68821 := g68819
private theorem h44_45 : Mixed 68821 68822 := r68821
private theorem h43_45 : Mixed 68820 68822 := mixed_join (b:=68821) h43_44 h44_45
private theorem h42_45 : Mixed 68819 68822 := mixed_join (b:=68820) h42_43 h43_45
private theorem h45_46 : Mixed 68822 68863 := g68821
private theorem h46_47 : Mixed 68863 68864 := r68863
private theorem h47_48 : Mixed 68864 68879 := g68863
private theorem h46_48 : Mixed 68863 68879 := mixed_join (b:=68864) h46_47 h47_48
private theorem h45_48 : Mixed 68822 68879 := mixed_join (b:=68863) h45_46 h46_48
private theorem h42_48 : Mixed 68819 68879 := mixed_join (b:=68822) h42_45 h45_48
private theorem h36_48 : Mixed 68777 68879 := mixed_join (b:=68819) h36_42 h42_48
private theorem h24_48 : Mixed 68729 68879 := mixed_join (b:=68777) h24_36 h36_48
private theorem h0_48 : Mixed 68581 68879 := mixed_join (b:=68729) h0_24 h24_48
private theorem h48_49 : Mixed 68879 68880 := r68879
private theorem h49_50 : Mixed 68880 68881 := g68879
private theorem h50_51 : Mixed 68881 68882 := r68881
private theorem h49_51 : Mixed 68880 68882 := mixed_join (b:=68881) h49_50 h50_51
private theorem h48_51 : Mixed 68879 68882 := mixed_join (b:=68880) h48_49 h49_51
private theorem h51_52 : Mixed 68882 68891 := g68881
private theorem h52_53 : Mixed 68891 68892 := r68891
private theorem h53_54 : Mixed 68892 68897 := g68891
private theorem h52_54 : Mixed 68891 68897 := mixed_join (b:=68892) h52_53 h53_54
private theorem h51_54 : Mixed 68882 68897 := mixed_join (b:=68891) h51_52 h52_54
private theorem h48_54 : Mixed 68879 68897 := mixed_join (b:=68882) h48_51 h51_54
private theorem h54_55 : Mixed 68897 68898 := r68897
private theorem h55_56 : Mixed 68898 68899 := g68897
private theorem h56_57 : Mixed 68899 68900 := r68899
private theorem h55_57 : Mixed 68898 68900 := mixed_join (b:=68899) h55_56 h56_57
private theorem h54_57 : Mixed 68897 68900 := mixed_join (b:=68898) h54_55 h55_57
private theorem h57_58 : Mixed 68900 68903 := g68899
private theorem h58_59 : Mixed 68903 68904 := r68903
private theorem h59_60 : Mixed 68904 68909 := g68903
private theorem h58_60 : Mixed 68903 68909 := mixed_join (b:=68904) h58_59 h59_60
private theorem h57_60 : Mixed 68900 68909 := mixed_join (b:=68903) h57_58 h58_60
private theorem h54_60 : Mixed 68897 68909 := mixed_join (b:=68900) h54_57 h57_60
private theorem h48_60 : Mixed 68879 68909 := mixed_join (b:=68897) h48_54 h54_60
private theorem h60_61 : Mixed 68909 68910 := r68909
private theorem h61_62 : Mixed 68910 68917 := g68909
private theorem h62_63 : Mixed 68917 68918 := r68917
private theorem h61_63 : Mixed 68910 68918 := mixed_join (b:=68917) h61_62 h62_63
private theorem h60_63 : Mixed 68909 68918 := mixed_join (b:=68910) h60_61 h61_63
private theorem h63_64 : Mixed 68918 68921 := g68917
private theorem h64_65 : Mixed 68921 68922 := r68921
private theorem h65_66 : Mixed 68922 68927 := g68921
private theorem h64_66 : Mixed 68921 68927 := mixed_join (b:=68922) h64_65 h65_66
private theorem h63_66 : Mixed 68918 68927 := mixed_join (b:=68921) h63_64 h64_66
private theorem h60_66 : Mixed 68909 68927 := mixed_join (b:=68918) h60_63 h63_66
private theorem h66_67 : Mixed 68927 68928 := r68927
private theorem h67_68 : Mixed 68928 68947 := g68927
private theorem h68_69 : Mixed 68947 68948 := r68947
private theorem h67_69 : Mixed 68928 68948 := mixed_join (b:=68947) h67_68 h68_69
private theorem h66_69 : Mixed 68927 68948 := mixed_join (b:=68928) h66_67 h67_69
private theorem h69_70 : Mixed 68948 68963 := g68947
private theorem h70_71 : Mixed 68963 68964 := r68963
private theorem h71_72 : Mixed 68964 68993 := g68963
private theorem h70_72 : Mixed 68963 68993 := mixed_join (b:=68964) h70_71 h71_72
private theorem h69_72 : Mixed 68948 68993 := mixed_join (b:=68963) h69_70 h70_72
private theorem h66_72 : Mixed 68927 68993 := mixed_join (b:=68948) h66_69 h69_72
private theorem h60_72 : Mixed 68909 68993 := mixed_join (b:=68927) h60_66 h66_72
private theorem h48_72 : Mixed 68879 68993 := mixed_join (b:=68909) h48_60 h60_72
private theorem h72_73 : Mixed 68993 68994 := r68993
private theorem h73_74 : Mixed 68994 69001 := g68993
private theorem h74_75 : Mixed 69001 69002 := r69001
private theorem h73_75 : Mixed 68994 69002 := mixed_join (b:=69001) h73_74 h74_75
private theorem h72_75 : Mixed 68993 69002 := mixed_join (b:=68994) h72_73 h73_75
private theorem h75_76 : Mixed 69002 69011 := g69001
private theorem h76_77 : Mixed 69011 69012 := r69011
private theorem h77_78 : Mixed 69012 69019 := g69011
private theorem h76_78 : Mixed 69011 69019 := mixed_join (b:=69012) h76_77 h77_78
private theorem h75_78 : Mixed 69002 69019 := mixed_join (b:=69011) h75_76 h76_78
private theorem h72_78 : Mixed 68993 69019 := mixed_join (b:=69002) h72_75 h75_78
private theorem h78_79 : Mixed 69019 69020 := r69019
private theorem h79_80 : Mixed 69020 69029 := g69019
private theorem h80_81 : Mixed 69029 69030 := r69029
private theorem h79_81 : Mixed 69020 69030 := mixed_join (b:=69029) h79_80 h80_81
private theorem h78_81 : Mixed 69019 69030 := mixed_join (b:=69020) h78_79 h79_81
private theorem h81_82 : Mixed 69030 69031 := g69029
private theorem h82_83 : Mixed 69031 69032 := r69031
private theorem h83_84 : Mixed 69032 69061 := g69031
private theorem h82_84 : Mixed 69031 69061 := mixed_join (b:=69032) h82_83 h83_84
private theorem h81_84 : Mixed 69030 69061 := mixed_join (b:=69031) h81_82 h82_84
private theorem h78_84 : Mixed 69019 69061 := mixed_join (b:=69030) h78_81 h81_84
private theorem h72_84 : Mixed 68993 69061 := mixed_join (b:=69019) h72_78 h78_84
private theorem h84_85 : Mixed 69061 69062 := r69061
private theorem h85_86 : Mixed 69062 69067 := g69061
private theorem h86_87 : Mixed 69067 69068 := r69067
private theorem h85_87 : Mixed 69062 69068 := mixed_join (b:=69067) h85_86 h86_87
private theorem h84_87 : Mixed 69061 69068 := mixed_join (b:=69062) h84_85 h85_87
private theorem h87_88 : Mixed 69068 69073 := g69067
private theorem h88_89 : Mixed 69073 69074 := r69073
private theorem h89_90 : Mixed 69074 69109 := g69073
private theorem h88_90 : Mixed 69073 69109 := mixed_join (b:=69074) h88_89 h89_90
private theorem h87_90 : Mixed 69068 69109 := mixed_join (b:=69073) h87_88 h88_90
private theorem h84_90 : Mixed 69061 69109 := mixed_join (b:=69068) h84_87 h87_90
private theorem h90_91 : Mixed 69109 69110 := r69109
private theorem h91_92 : Mixed 69110 69119 := g69109
private theorem h92_93 : Mixed 69119 69120 := r69119
private theorem h91_93 : Mixed 69110 69120 := mixed_join (b:=69119) h91_92 h92_93
private theorem h90_93 : Mixed 69109 69120 := mixed_join (b:=69110) h90_91 h91_93
private theorem h93_94 : Mixed 69120 69127 := g69119
private theorem h94_95 : Mixed 69127 69128 := r69127
private theorem h95_96 : Mixed 69128 69143 := g69127
private theorem h94_96 : Mixed 69127 69143 := mixed_join (b:=69128) h94_95 h95_96
private theorem h93_96 : Mixed 69120 69143 := mixed_join (b:=69127) h93_94 h94_96
private theorem h90_96 : Mixed 69109 69143 := mixed_join (b:=69120) h90_93 h93_96
private theorem h84_96 : Mixed 69061 69143 := mixed_join (b:=69109) h84_90 h90_96
private theorem h72_96 : Mixed 68993 69143 := mixed_join (b:=69061) h72_84 h84_96
private theorem h48_96 : Mixed 68879 69143 := mixed_join (b:=68993) h48_72 h72_96
private theorem h0_96 : Mixed 68581 69143 := mixed_join (b:=68879) h0_48 h48_96
public theorem rows : Mixed 68581 69143 := h0_96
end ButheNumeric.Rect.RectGroup144
