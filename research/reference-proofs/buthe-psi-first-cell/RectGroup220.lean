module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup220
private theorem s109937x0_1 : Sum (candidate 109937) 1 125 (-249) := checked (by decide +kernel)
private theorem p109937x0_1 : Sum (page 109937) 0 32 8340 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109937x1_2 : Sum (page 109937) 32 32 (-6687) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109937x2_3 : Sum (page 109937) 64 7 3097 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109937x1_3 : Sum (page 109937) 32 39 (-3590) := join (a:=32) (n:=32) (m:=7) (z:=(-6687)) (w:=3097) p109937x1_2 p109937x2_3
private theorem p109937x0_3 : Sum (page 109937) 0 71 4750 := join (a:=0) (n:=32) (m:=39) (z:=8340) (w:=(-3590)) p109937x0_1 p109937x1_3
private theorem r109937 : Mixed 109937 109938 := rect_one (certify (K:=125) (blocks:=71) (s:=(-249)) (t:=4750) (by decide +kernel) s109937x0_1 p109937x0_3 (by decide +kernel))
private theorem g109937 : Mixed 109938 109943 := from_sparse (skip_interval (n:=5) (w:=0x2018102202) (by decide +kernel))
private theorem s109943x0_1 : Sum (candidate 109943) 1 125 (-252) := checked (by decide +kernel)
private theorem p109943x0_1 : Sum (page 109943) 0 32 8344 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109943x1_2 : Sum (page 109943) 32 32 (-6693) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109943x2_3 : Sum (page 109943) 64 7 3102 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109943x1_3 : Sum (page 109943) 32 39 (-3591) := join (a:=32) (n:=32) (m:=7) (z:=(-6693)) (w:=3102) p109943x1_2 p109943x2_3
private theorem p109943x0_3 : Sum (page 109943) 0 71 4753 := join (a:=0) (n:=32) (m:=39) (z:=8344) (w:=(-3591)) p109943x0_1 p109943x1_3
private theorem r109943 : Mixed 109943 109944 := rect_one (certify (K:=125) (blocks:=71) (s:=(-252)) (t:=4753) (by decide +kernel) s109943x0_1 p109943x0_3 (by decide +kernel))
private theorem g109943 : Mixed 109944 109961 := from_sparse (skip_interval (n:=17) (w:=0x8018083e04028081280158080e04018080a08) (by decide +kernel))
private theorem s109961x0_1 : Sum (candidate 109961) 1 125 (-210) := checked (by decide +kernel)
private theorem p109961x0_1 : Sum (page 109961) 0 32 8312 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109961x1_2 : Sum (page 109961) 32 32 (-6697) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109961x2_3 : Sum (page 109961) 64 7 3096 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109961x1_3 : Sum (page 109961) 32 39 (-3601) := join (a:=32) (n:=32) (m:=7) (z:=(-6697)) (w:=3096) p109961x1_2 p109961x2_3
private theorem p109961x0_3 : Sum (page 109961) 0 71 4711 := join (a:=0) (n:=32) (m:=39) (z:=8312) (w:=(-3601)) p109961x0_1 p109961x1_3
private theorem r109961 : Mixed 109961 109962 := rect_one (certify (K:=125) (blocks:=71) (s:=(-210)) (t:=4711) (by decide +kernel) s109961x0_1 p109961x0_3 (by decide +kernel))
private theorem g109961 : Mixed 109962 109987 := from_sparse (skip_interval (n:=25) (w:=0x2028800602368108e020182032020881036028a8401602018100e02) (by decide +kernel))
private theorem s109987x0_1 : Sum (candidate 109987) 1 125 (-251) := checked (by decide +kernel)
private theorem p109987x0_1 : Sum (page 109987) 0 32 8354 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109987x1_2 : Sum (page 109987) 32 32 (-6690) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109987x2_3 : Sum (page 109987) 64 7 3088 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p109987x1_3 : Sum (page 109987) 32 39 (-3602) := join (a:=32) (n:=32) (m:=7) (z:=(-6690)) (w:=3088) p109987x1_2 p109987x2_3
private theorem p109987x0_3 : Sum (page 109987) 0 71 4752 := join (a:=0) (n:=32) (m:=39) (z:=8354) (w:=(-3602)) p109987x0_1 p109987x1_3
private theorem r109987 : Mixed 109987 109988 := rect_one (certify (K:=125) (blocks:=71) (s:=(-251)) (t:=4752) (by decide +kernel) s109987x0_1 p109987x0_3 (by decide +kernel))
private theorem g109987 : Mixed 109988 110017 := from_sparse (skip_interval (n:=29) (w:=0x40028080604058082e08048080a041480806109e8083a04018081a08038081204) (by decide +kernel))
private theorem s110017x0_1 : Sum (candidate 110017) 1 125 (-205) := checked (by decide +kernel)
private theorem p110017x0_1 : Sum (page 110017) 0 32 8361 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110017x1_2 : Sum (page 110017) 32 32 (-6744) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110017x2_3 : Sum (page 110017) 64 7 3089 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110017x1_3 : Sum (page 110017) 32 39 (-3655) := join (a:=32) (n:=32) (m:=7) (z:=(-6744)) (w:=3089) p110017x1_2 p110017x2_3
private theorem p110017x0_3 : Sum (page 110017) 0 71 4706 := join (a:=0) (n:=32) (m:=39) (z:=8361) (w:=(-3655)) p110017x0_1 p110017x1_3
private theorem r110017 : Mixed 110017 110018 := rect_one (certify (K:=125) (blocks:=71) (s:=(-205)) (t:=4706) (by decide +kernel) s110017x0_1 p110017x0_3 (by decide +kernel))
private theorem g110017 : Mixed 110018 110023 := from_sparse (skip_interval (n:=5) (w:=0x2868100602) (by decide +kernel))
private theorem s110023x0_1 : Sum (candidate 110023) 1 125 (-195) := checked (by decide +kernel)
private theorem p110023x0_1 : Sum (page 110023) 0 32 8353 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110023x1_2 : Sum (page 110023) 32 32 (-6742) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110023x2_3 : Sum (page 110023) 64 7 3085 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110023x1_3 : Sum (page 110023) 32 39 (-3657) := join (a:=32) (n:=32) (m:=7) (z:=(-6742)) (w:=3085) p110023x1_2 p110023x2_3
private theorem p110023x0_3 : Sum (page 110023) 0 71 4696 := join (a:=0) (n:=32) (m:=39) (z:=8353) (w:=(-3657)) p110023x0_1 p110023x1_3
private theorem r110023 : Mixed 110023 110024 := rect_one (certify (K:=125) (blocks:=71) (s:=(-195)) (t:=4696) (by decide +kernel) s110023x0_1 p110023x0_3 (by decide +kernel))
private theorem g110023 : Mixed 110024 110039 := from_sparse (skip_interval (n:=15) (w:=0x80604028080e10018082604178083608) (by decide +kernel))
private theorem s110039x0_1 : Sum (candidate 110039) 1 124 (-190) := checked (by decide +kernel)
private theorem p110039x0_1 : Sum (page 110039) 0 32 8318 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110039x1_2 : Sum (page 110039) 32 32 (-6757) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110039x2_3 : Sum (page 110039) 64 7 3094 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110039x1_3 : Sum (page 110039) 32 39 (-3663) := join (a:=32) (n:=32) (m:=7) (z:=(-6757)) (w:=3094) p110039x1_2 p110039x2_3
private theorem p110039x0_3 : Sum (page 110039) 0 71 4655 := join (a:=0) (n:=32) (m:=39) (z:=8318) (w:=(-3663)) p110039x0_1 p110039x1_3
private theorem r110039 : Mixed 110039 110040 := rect_one (certify (K:=124) (blocks:=71) (s:=(-190)) (t:=4655) (by decide +kernel) s110039x0_1 p110039x0_3 (by decide +kernel))
private theorem g110039 : Mixed 110040 110051 := from_sparse (skip_interval (n:=11) (w:=0x80620038080a04048082208) (by decide +kernel))
private theorem s110051x0_1 : Sum (candidate 110051) 1 124 (-194) := checked (by decide +kernel)
private theorem p110051x0_1 : Sum (page 110051) 0 32 8335 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110051x1_2 : Sum (page 110051) 32 32 (-6763) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110051x2_3 : Sum (page 110051) 64 7 3087 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110051x1_3 : Sum (page 110051) 32 39 (-3676) := join (a:=32) (n:=32) (m:=7) (z:=(-6763)) (w:=3087) p110051x1_2 p110051x2_3
private theorem p110051x0_3 : Sum (page 110051) 0 71 4659 := join (a:=0) (n:=32) (m:=39) (z:=8335) (w:=(-3676)) p110051x0_1 p110051x1_3
private theorem r110051 : Mixed 110051 110052 := rect_one (certify (K:=124) (blocks:=71) (s:=(-194)) (t:=4659) (by decide +kernel) s110051x0_1 p110051x0_3 (by decide +kernel))
private theorem g110051 : Mixed 110052 110059 := from_sparse (skip_interval (n:=7) (w:=0x93a08018094e04) (by decide +kernel))
private theorem s110059x0_1 : Sum (candidate 110059) 1 124 (-168) := checked (by decide +kernel)
private theorem p110059x0_1 : Sum (page 110059) 0 32 8343 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110059x1_2 : Sum (page 110059) 32 32 (-6803) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110059x2_3 : Sum (page 110059) 64 7 3093 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110059x1_3 : Sum (page 110059) 32 39 (-3710) := join (a:=32) (n:=32) (m:=7) (z:=(-6803)) (w:=3093) p110059x1_2 p110059x2_3
private theorem p110059x0_3 : Sum (page 110059) 0 71 4633 := join (a:=0) (n:=32) (m:=39) (z:=8343) (w:=(-3710)) p110059x0_1 p110059x1_3
private theorem r110059 : Mixed 110059 110060 := rect_one (certify (K:=124) (blocks:=71) (s:=(-168)) (t:=4633) (by decide +kernel) s110059x0_1 p110059x0_3 (by decide +kernel))
private theorem g110059 : Mixed 110060 110063 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s110063x0_1 : Sum (candidate 110063) 1 124 (-186) := checked (by decide +kernel)
private theorem p110063x0_1 : Sum (page 110063) 0 32 8360 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110063x1_2 : Sum (page 110063) 32 32 (-6802) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110063x2_3 : Sum (page 110063) 64 7 3093 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110063x1_3 : Sum (page 110063) 32 39 (-3709) := join (a:=32) (n:=32) (m:=7) (z:=(-6802)) (w:=3093) p110063x1_2 p110063x2_3
private theorem p110063x0_3 : Sum (page 110063) 0 71 4651 := join (a:=0) (n:=32) (m:=39) (z:=8360) (w:=(-3709)) p110063x0_1 p110063x1_3
private theorem r110063 : Mixed 110063 110064 := rect_one (certify (K:=124) (blocks:=71) (s:=(-186)) (t:=4651) (by decide +kernel) s110063x0_1 p110063x0_3 (by decide +kernel))
private theorem g110063 : Mixed 110064 110069 := from_sparse (skip_interval (n:=5) (w:=0x4018080a10) (by decide +kernel))
private theorem s110069x0_1 : Sum (candidate 110069) 1 124 (-194) := checked (by decide +kernel)
private theorem p110069x0_1 : Sum (page 110069) 0 32 8367 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110069x1_2 : Sum (page 110069) 32 32 (-6802) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110069x2_3 : Sum (page 110069) 64 7 3094 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110069x1_3 : Sum (page 110069) 32 39 (-3708) := join (a:=32) (n:=32) (m:=7) (z:=(-6802)) (w:=3094) p110069x1_2 p110069x2_3
private theorem p110069x0_3 : Sum (page 110069) 0 71 4659 := join (a:=0) (n:=32) (m:=39) (z:=8367) (w:=(-3708)) p110069x0_1 p110069x1_3
private theorem r110069 : Mixed 110069 110070 := rect_one (certify (K:=124) (blocks:=71) (s:=(-194)) (t:=4659) (by decide +kernel) s110069x0_1 p110069x0_3 (by decide +kernel))
private theorem g110069 : Mixed 110070 110083 := from_sparse (skip_interval (n:=13) (w:=0x20fb5d2e02058103202018201a02) (by decide +kernel))
private theorem s110083x0_1 : Sum (candidate 110083) 1 124 (-227) := checked (by decide +kernel)
private theorem p110083x0_1 : Sum (page 110083) 0 32 8385 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110083x1_2 : Sum (page 110083) 32 32 (-6776) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110083x2_3 : Sum (page 110083) 64 7 3083 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110083x1_3 : Sum (page 110083) 32 39 (-3693) := join (a:=32) (n:=32) (m:=7) (z:=(-6776)) (w:=3083) p110083x1_2 p110083x2_3
private theorem p110083x0_3 : Sum (page 110083) 0 71 4692 := join (a:=0) (n:=32) (m:=39) (z:=8385) (w:=(-3693)) p110083x0_1 p110083x1_3
private theorem r110083 : Mixed 110083 110084 := rect_one (certify (K:=124) (blocks:=71) (s:=(-227)) (t:=4692) (by decide +kernel) s110083x0_1 p110083x0_3 (by decide +kernel))
private theorem g110083 : Mixed 110084 110119 := from_sparse (skip_interval (n:=35) (w:=0x80e04048083a204a8080604338080a08018082e0405808121002808b204018080e088d8080604) (by decide +kernel))
private theorem s110119x0_1 : Sum (candidate 110119) 1 124 (-202) := checked (by decide +kernel)
private theorem p110119x0_1 : Sum (page 110119) 0 32 8380 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110119x1_2 : Sum (page 110119) 32 32 (-6800) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110119x2_3 : Sum (page 110119) 64 7 3087 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110119x1_3 : Sum (page 110119) 32 39 (-3713) := join (a:=32) (n:=32) (m:=7) (z:=(-6800)) (w:=3087) p110119x1_2 p110119x2_3
private theorem p110119x0_3 : Sum (page 110119) 0 71 4667 := join (a:=0) (n:=32) (m:=39) (z:=8380) (w:=(-3713)) p110119x0_1 p110119x1_3
private theorem r110119 : Mixed 110119 110120 := rect_one (certify (K:=124) (blocks:=71) (s:=(-202)) (t:=4667) (by decide +kernel) s110119x0_1 p110119x0_3 (by decide +kernel))
private theorem g110119 : Mixed 110120 110129 := from_sparse (skip_interval (n:=9) (w:=0x1001808fa04068080608) (by decide +kernel))
private theorem s110129x0_1 : Sum (candidate 110129) 1 124 (-194) := checked (by decide +kernel)
private theorem p110129x0_1 : Sum (page 110129) 0 32 8386 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110129x1_2 : Sum (page 110129) 32 32 (-6814) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110129x2_3 : Sum (page 110129) 64 7 3087 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110129x1_3 : Sum (page 110129) 32 39 (-3727) := join (a:=32) (n:=32) (m:=7) (z:=(-6814)) (w:=3087) p110129x1_2 p110129x2_3
private theorem p110129x0_3 : Sum (page 110129) 0 71 4659 := join (a:=0) (n:=32) (m:=39) (z:=8386) (w:=(-3727)) p110129x0_1 p110129x1_3
private theorem r110129 : Mixed 110129 110130 := rect_one (certify (K:=124) (blocks:=71) (s:=(-194)) (t:=4659) (by decide +kernel) s110129x0_1 p110129x0_3 (by decide +kernel))
private theorem g110129 : Mixed 110130 110161 := from_sparse (skip_interval (n:=31) (w:=0x400e02018100a021d8201202068102e02019001602298100602788200a020d8100e02) (by decide +kernel))
private theorem s110161x0_1 : Sum (candidate 110161) 1 124 (-182) := checked (by decide +kernel)
private theorem p110161x0_1 : Sum (page 110161) 0 32 8370 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110161x1_2 : Sum (page 110161) 32 32 (-6820) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110161x2_3 : Sum (page 110161) 64 7 3097 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110161x1_3 : Sum (page 110161) 32 39 (-3723) := join (a:=32) (n:=32) (m:=7) (z:=(-6820)) (w:=3097) p110161x1_2 p110161x2_3
private theorem p110161x0_3 : Sum (page 110161) 0 71 4647 := join (a:=0) (n:=32) (m:=39) (z:=8370) (w:=(-3723)) p110161x0_1 p110161x1_3
private theorem r110161 : Mixed 110161 110162 := rect_one (certify (K:=124) (blocks:=71) (s:=(-182)) (t:=4647) (by decide +kernel) s110161x0_1 p110161x0_3 (by decide +kernel))
private theorem g110161 : Mixed 110162 110183 := from_sparse (skip_interval (n:=21) (w:=0x201811de02088800602038110602048205202028100602) (by decide +kernel))
private theorem s110183x0_1 : Sum (candidate 110183) 1 124 (-184) := checked (by decide +kernel)
private theorem p110183x0_1 : Sum (page 110183) 0 32 8347 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110183x1_2 : Sum (page 110183) 32 32 (-6780) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110183x2_3 : Sum (page 110183) 64 7 3082 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110183x1_3 : Sum (page 110183) 32 39 (-3698) := join (a:=32) (n:=32) (m:=7) (z:=(-6780)) (w:=3082) p110183x1_2 p110183x2_3
private theorem p110183x0_3 : Sum (page 110183) 0 71 4649 := join (a:=0) (n:=32) (m:=39) (z:=8347) (w:=(-3698)) p110183x0_1 p110183x1_3
private theorem r110183 : Mixed 110183 110184 := rect_one (certify (K:=124) (blocks:=71) (s:=(-184)) (t:=4649) (by decide +kernel) s110183x0_1 p110183x0_3 (by decide +kernel))
private theorem g110183 : Mixed 110184 110221 := from_sparse (skip_interval (n:=37) (w:=0x40980806080280a66040180816805f80812046080862080180a0e0402808061032809f6040d8080a08) (by decide +kernel))
private theorem s110221x0_1 : Sum (candidate 110221) 1 124 (-147) := checked (by decide +kernel)
private theorem p110221x0_1 : Sum (page 110221) 0 32 8294 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110221x1_2 : Sum (page 110221) 32 32 (-6747) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110221x2_3 : Sum (page 110221) 64 7 3065 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110221x1_3 : Sum (page 110221) 32 39 (-3682) := join (a:=32) (n:=32) (m:=7) (z:=(-6747)) (w:=3065) p110221x1_2 p110221x2_3
private theorem p110221x0_3 : Sum (page 110221) 0 71 4612 := join (a:=0) (n:=32) (m:=39) (z:=8294) (w:=(-3682)) p110221x0_1 p110221x1_3
private theorem r110221 : Mixed 110221 110222 := rect_one (certify (K:=124) (blocks:=71) (s:=(-147)) (t:=4612) (by decide +kernel) s110221x0_1 p110221x0_3 (by decide +kernel))
private theorem g110221 : Mixed 110222 110233 := from_sparse (skip_interval (n:=11) (w:=0x20f202018101a020c8401202) (by decide +kernel))
private theorem s110233x0_1 : Sum (candidate 110233) 1 124 (-172) := checked (by decide +kernel)
private theorem p110233x0_1 : Sum (page 110233) 0 32 8324 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110233x1_2 : Sum (page 110233) 32 32 (-6757) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110233x2_3 : Sum (page 110233) 64 7 3070 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110233x1_3 : Sum (page 110233) 32 39 (-3687) := join (a:=32) (n:=32) (m:=7) (z:=(-6757)) (w:=3070) p110233x1_2 p110233x2_3
private theorem p110233x0_3 : Sum (page 110233) 0 71 4637 := join (a:=0) (n:=32) (m:=39) (z:=8324) (w:=(-3687)) p110233x0_1 p110233x1_3
private theorem r110233 : Mixed 110233 110234 := rect_one (certify (K:=124) (blocks:=71) (s:=(-172)) (t:=4637) (by decide +kernel) s110233x0_1 p110233x0_3 (by decide +kernel))
private theorem g110233 : Mixed 110234 110237 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s110237x0_1 : Sum (candidate 110237) 1 124 (-167) := checked (by decide +kernel)
private theorem p110237x0_1 : Sum (page 110237) 0 32 8325 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110237x1_2 : Sum (page 110237) 32 32 (-6769) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110237x2_3 : Sum (page 110237) 64 7 3076 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110237x1_3 : Sum (page 110237) 32 39 (-3693) := join (a:=32) (n:=32) (m:=7) (z:=(-6769)) (w:=3076) p110237x1_2 p110237x2_3
private theorem p110237x0_3 : Sum (page 110237) 0 71 4632 := join (a:=0) (n:=32) (m:=39) (z:=8325) (w:=(-3693)) p110237x0_1 p110237x1_3
private theorem r110237 : Mixed 110237 110238 := rect_one (certify (K:=124) (blocks:=71) (s:=(-167)) (t:=4632) (by decide +kernel) s110237x0_1 p110237x0_3 (by decide +kernel))
private theorem g110237 : Mixed 110238 110251 := from_sparse (skip_interval (n:=13) (w:=0x2148200602028100e02288802e02) (by decide +kernel))
private theorem s110251x0_1 : Sum (candidate 110251) 1 124 (-201) := checked (by decide +kernel)
private theorem p110251x0_1 : Sum (page 110251) 0 32 8351 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110251x1_2 : Sum (page 110251) 32 32 (-6761) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110251x2_3 : Sum (page 110251) 64 7 3076 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110251x1_3 : Sum (page 110251) 32 39 (-3685) := join (a:=32) (n:=32) (m:=7) (z:=(-6761)) (w:=3076) p110251x1_2 p110251x2_3
private theorem p110251x0_3 : Sum (page 110251) 0 71 4666 := join (a:=0) (n:=32) (m:=39) (z:=8351) (w:=(-3685)) p110251x0_1 p110251x1_3
private theorem r110251 : Mixed 110251 110252 := rect_one (certify (K:=124) (blocks:=71) (s:=(-201)) (t:=4666) (by decide +kernel) s110251x0_1 p110251x0_3 (by decide +kernel))
private theorem g110251 : Mixed 110252 110261 := from_sparse (skip_interval (n:=9) (w:=0x4048080e10028080604) (by decide +kernel))
private theorem s110261x0_1 : Sum (candidate 110261) 1 124 (-225) := checked (by decide +kernel)
private theorem p110261x0_1 : Sum (page 110261) 0 32 8365 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110261x1_2 : Sum (page 110261) 32 32 (-6765) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110261x2_3 : Sum (page 110261) 64 7 3090 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110261x1_3 : Sum (page 110261) 32 39 (-3675) := join (a:=32) (n:=32) (m:=7) (z:=(-6765)) (w:=3090) p110261x1_2 p110261x2_3
private theorem p110261x0_3 : Sum (page 110261) 0 71 4690 := join (a:=0) (n:=32) (m:=39) (z:=8365) (w:=(-3675)) p110261x0_1 p110261x1_3
private theorem r110261 : Mixed 110261 110262 := rect_one (certify (K:=124) (blocks:=71) (s:=(-225)) (t:=4690) (by decide +kernel) s110261x0_1 p110261x0_3 (by decide +kernel))
private theorem g110261 : Mixed 110262 110269 := from_sparse (skip_interval (n:=7) (w:=0x103e02018208e02) (by decide +kernel))
private theorem s110269x0_1 : Sum (candidate 110269) 1 124 (-215) := checked (by decide +kernel)
private theorem p110269x0_1 : Sum (page 110269) 0 32 8360 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110269x1_2 : Sum (page 110269) 32 32 (-6763) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110269x2_3 : Sum (page 110269) 64 7 3083 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110269x1_3 : Sum (page 110269) 32 39 (-3680) := join (a:=32) (n:=32) (m:=7) (z:=(-6763)) (w:=3083) p110269x1_2 p110269x2_3
private theorem p110269x0_3 : Sum (page 110269) 0 71 4680 := join (a:=0) (n:=32) (m:=39) (z:=8360) (w:=(-3680)) p110269x0_1 p110269x1_3
private theorem r110269 : Mixed 110269 110270 := rect_one (certify (K:=124) (blocks:=71) (s:=(-215)) (t:=4680) (by decide +kernel) s110269x0_1 p110269x0_3 (by decide +kernel))
private theorem g110269 : Mixed 110270 110273 := from_sparse (skip_interval (n:=3) (w:=0x1000602) (by decide +kernel))
private theorem s110273x0_1 : Sum (candidate 110273) 1 124 (-226) := checked (by decide +kernel)
private theorem p110273x0_1 : Sum (page 110273) 0 32 8360 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110273x1_2 : Sum (page 110273) 32 32 (-6749) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110273x2_3 : Sum (page 110273) 64 7 3080 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110273x1_3 : Sum (page 110273) 32 39 (-3669) := join (a:=32) (n:=32) (m:=7) (z:=(-6749)) (w:=3080) p110273x1_2 p110273x2_3
private theorem p110273x0_3 : Sum (page 110273) 0 71 4691 := join (a:=0) (n:=32) (m:=39) (z:=8360) (w:=(-3669)) p110273x0_1 p110273x1_3
private theorem r110273 : Mixed 110273 110274 := rect_one (certify (K:=124) (blocks:=71) (s:=(-226)) (t:=4691) (by decide +kernel) s110273x0_1 p110273x0_3 (by decide +kernel))
private theorem g110273 : Mixed 110274 110281 := from_sparse (skip_interval (n:=7) (w:=0x201a02048103202) (by decide +kernel))
private theorem s110281x0_1 : Sum (candidate 110281) 1 124 (-232) := checked (by decide +kernel)
private theorem p110281x0_1 : Sum (page 110281) 0 32 8357 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110281x1_2 : Sum (page 110281) 32 32 (-6739) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110281x2_3 : Sum (page 110281) 64 7 3079 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110281x1_3 : Sum (page 110281) 32 39 (-3660) := join (a:=32) (n:=32) (m:=7) (z:=(-6739)) (w:=3079) p110281x1_2 p110281x2_3
private theorem p110281x0_3 : Sum (page 110281) 0 71 4697 := join (a:=0) (n:=32) (m:=39) (z:=8357) (w:=(-3660)) p110281x0_1 p110281x1_3
private theorem r110281 : Mixed 110281 110282 := rect_one (certify (K:=124) (blocks:=71) (s:=(-232)) (t:=4697) (by decide +kernel) s110281x0_1 p110281x0_3 (by decide +kernel))
private theorem g110281 : Mixed 110282 110291 := from_sparse (skip_interval (n:=9) (w:=0x2018403a02028100602) (by decide +kernel))
private theorem s110291x0_1 : Sum (candidate 110291) 1 124 (-227) := checked (by decide +kernel)
private theorem p110291x0_1 : Sum (page 110291) 0 32 8345 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110291x1_2 : Sum (page 110291) 32 32 (-6730) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110291x2_3 : Sum (page 110291) 64 7 3077 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110291x1_3 : Sum (page 110291) 32 39 (-3653) := join (a:=32) (n:=32) (m:=7) (z:=(-6730)) (w:=3077) p110291x1_2 p110291x2_3
private theorem p110291x0_3 : Sum (page 110291) 0 71 4692 := join (a:=0) (n:=32) (m:=39) (z:=8345) (w:=(-3653)) p110291x0_1 p110291x1_3
private theorem r110291 : Mixed 110291 110292 := rect_one (certify (K:=124) (blocks:=71) (s:=(-227)) (t:=4692) (by decide +kernel) s110291x0_1 p110291x0_3 (by decide +kernel))
private theorem g110291 : Mixed 110292 110311 := from_sparse (skip_interval (n:=19) (w:=0x85e04018080a202480806041880816080d8086a04) (by decide +kernel))
private theorem s110311x0_1 : Sum (candidate 110311) 1 124 (-240) := checked (by decide +kernel)
private theorem p110311x0_1 : Sum (page 110311) 0 32 8339 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110311x1_2 : Sum (page 110311) 32 32 (-6718) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110311x2_3 : Sum (page 110311) 64 7 3084 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110311x1_3 : Sum (page 110311) 32 39 (-3634) := join (a:=32) (n:=32) (m:=7) (z:=(-6718)) (w:=3084) p110311x1_2 p110311x2_3
private theorem p110311x0_3 : Sum (page 110311) 0 71 4705 := join (a:=0) (n:=32) (m:=39) (z:=8339) (w:=(-3634)) p110311x0_1 p110311x1_3
private theorem r110311 : Mixed 110311 110312 := rect_one (certify (K:=124) (blocks:=71) (s:=(-240)) (t:=4705) (by decide +kernel) s110311x0_1 p110311x0_3 (by decide +kernel))
private theorem g110311 : Mixed 110312 110321 := from_sparse (skip_interval (n:=9) (w:=0x1001808d604028081208) (by decide +kernel))
private theorem s110321x0_1 : Sum (candidate 110321) 1 124 (-221) := checked (by decide +kernel)
private theorem p110321x0_1 : Sum (page 110321) 0 32 8330 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110321x1_2 : Sum (page 110321) 32 32 (-6730) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110321x2_3 : Sum (page 110321) 64 7 3086 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110321x1_3 : Sum (page 110321) 32 39 (-3644) := join (a:=32) (n:=32) (m:=7) (z:=(-6730)) (w:=3086) p110321x1_2 p110321x2_3
private theorem p110321x0_3 : Sum (page 110321) 0 71 4686 := join (a:=0) (n:=32) (m:=39) (z:=8330) (w:=(-3644)) p110321x0_1 p110321x1_3
private theorem r110321 : Mixed 110321 110322 := rect_one (certify (K:=124) (blocks:=71) (s:=(-221)) (t:=4686) (by decide +kernel) s110321x0_1 p110321x0_3 (by decide +kernel))
private theorem g110321 : Mixed 110322 110323 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s110323x0_1 : Sum (candidate 110323) 1 124 (-221) := checked (by decide +kernel)
private theorem p110323x0_1 : Sum (page 110323) 0 32 8325 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110323x1_2 : Sum (page 110323) 32 32 (-6729) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110323x2_3 : Sum (page 110323) 64 7 3090 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110323x1_3 : Sum (page 110323) 32 39 (-3639) := join (a:=32) (n:=32) (m:=7) (z:=(-6729)) (w:=3090) p110323x1_2 p110323x2_3
private theorem p110323x0_3 : Sum (page 110323) 0 71 4686 := join (a:=0) (n:=32) (m:=39) (z:=8325) (w:=(-3639)) p110323x0_1 p110323x1_3
private theorem r110323 : Mixed 110323 110324 := rect_one (certify (K:=124) (blocks:=71) (s:=(-221)) (t:=4686) (by decide +kernel) s110323x0_1 p110323x0_3 (by decide +kernel))
private theorem g110323 : Mixed 110324 110339 := from_sparse (skip_interval (n:=15) (w:=0x80700028082604048083e08038080604) (by decide +kernel))
private theorem s110339x0_1 : Sum (candidate 110339) 1 124 (-218) := checked (by decide +kernel)
private theorem p110339x0_1 : Sum (page 110339) 0 32 8346 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110339x1_2 : Sum (page 110339) 32 32 (-6764) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110339x2_3 : Sum (page 110339) 64 7 3101 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110339x1_3 : Sum (page 110339) 32 39 (-3663) := join (a:=32) (n:=32) (m:=7) (z:=(-6764)) (w:=3101) p110339x1_2 p110339x2_3
private theorem p110339x0_3 : Sum (page 110339) 0 71 4683 := join (a:=0) (n:=32) (m:=39) (z:=8346) (w:=(-3663)) p110339x0_1 p110339x1_3
private theorem r110339 : Mixed 110339 110340 := rect_one (certify (K:=124) (blocks:=71) (s:=(-218)) (t:=4683) (by decide +kernel) s110339x0_1 p110339x0_3 (by decide +kernel))
private theorem g110339 : Mixed 110340 110359 := from_sparse (skip_interval (n:=19) (w:=0x9520401809a610518083604088080a08018080e04) (by decide +kernel))
private theorem s110359x0_1 : Sum (candidate 110359) 1 124 (-234) := checked (by decide +kernel)
private theorem p110359x0_1 : Sum (page 110359) 0 32 8348 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110359x1_2 : Sum (page 110359) 32 32 (-6716) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110359x2_3 : Sum (page 110359) 64 7 3067 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110359x1_3 : Sum (page 110359) 32 39 (-3649) := join (a:=32) (n:=32) (m:=7) (z:=(-6716)) (w:=3067) p110359x1_2 p110359x2_3
private theorem p110359x0_3 : Sum (page 110359) 0 71 4699 := join (a:=0) (n:=32) (m:=39) (z:=8348) (w:=(-3649)) p110359x0_1 p110359x1_3
private theorem r110359 : Mixed 110359 110360 := rect_one (certify (K:=124) (blocks:=71) (s:=(-234)) (t:=4699) (by decide +kernel) s110359x0_1 p110359x0_3 (by decide +kernel))
private theorem g110359 : Mixed 110360 110419 := from_sparse (skip_interval (n:=59) (w:=0x8da10018085204038080608058080a0428808e2401a808060402808ca08018087604538081210038082204018082e083e8080604098080e20048080a04058080608) (by decide +kernel))
private theorem s110419x0_1 : Sum (candidate 110419) 1 124 (-262) := checked (by decide +kernel)
private theorem p110419x0_1 : Sum (page 110419) 0 32 8292 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110419x1_2 : Sum (page 110419) 32 32 (-6668) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110419x2_3 : Sum (page 110419) 64 7 3103 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110419x1_3 : Sum (page 110419) 32 39 (-3565) := join (a:=32) (n:=32) (m:=7) (z:=(-6668)) (w:=3103) p110419x1_2 p110419x2_3
private theorem p110419x0_3 : Sum (page 110419) 0 71 4727 := join (a:=0) (n:=32) (m:=39) (z:=8292) (w:=(-3565)) p110419x0_1 p110419x1_3
private theorem r110419 : Mixed 110419 110420 := rect_one (certify (K:=124) (blocks:=71) (s:=(-262)) (t:=4727) (by decide +kernel) s110419x0_1 p110419x0_3 (by decide +kernel))
private theorem g110419 : Mixed 110420 110431 := from_sparse (skip_interval (n:=11) (w:=0x816040180832080b8081204) (by decide +kernel))
private theorem s110431x0_1 : Sum (candidate 110431) 1 124 (-265) := checked (by decide +kernel)
private theorem p110431x0_1 : Sum (page 110431) 0 32 8312 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110431x1_2 : Sum (page 110431) 32 32 (-6680) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110431x2_3 : Sum (page 110431) 64 7 3098 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110431x1_3 : Sum (page 110431) 32 39 (-3582) := join (a:=32) (n:=32) (m:=7) (z:=(-6680)) (w:=3098) p110431x1_2 p110431x2_3
private theorem p110431x0_3 : Sum (page 110431) 0 71 4730 := join (a:=0) (n:=32) (m:=39) (z:=8312) (w:=(-3582)) p110431x0_1 p110431x1_3
private theorem r110431 : Mixed 110431 110432 := rect_one (certify (K:=124) (blocks:=71) (s:=(-265)) (t:=4730) (by decide +kernel) s110431x0_1 p110431x0_3 (by decide +kernel))
private theorem g110431 : Mixed 110432 110437 := from_sparse (skip_interval (n:=5) (w:=0x4028080620) (by decide +kernel))
private theorem s110437x0_1 : Sum (candidate 110437) 1 124 (-237) := checked (by decide +kernel)
private theorem p110437x0_1 : Sum (page 110437) 0 32 8304 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110437x1_2 : Sum (page 110437) 32 32 (-6690) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110437x2_3 : Sum (page 110437) 64 7 3088 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110437x1_3 : Sum (page 110437) 32 39 (-3602) := join (a:=32) (n:=32) (m:=7) (z:=(-6690)) (w:=3088) p110437x1_2 p110437x2_3
private theorem p110437x0_3 : Sum (page 110437) 0 71 4702 := join (a:=0) (n:=32) (m:=39) (z:=8304) (w:=(-3602)) p110437x0_1 p110437x1_3
private theorem r110437 : Mixed 110437 110438 := rect_one (certify (K:=124) (blocks:=71) (s:=(-237)) (t:=4702) (by decide +kernel) s110437x0_1 p110437x0_3 (by decide +kernel))
private theorem g110437 : Mixed 110438 110441 := from_sparse (skip_interval (n:=3) (w:=0x201202) (by decide +kernel))
private theorem s110441x0_1 : Sum (candidate 110441) 1 124 (-255) := checked (by decide +kernel)
private theorem p110441x0_1 : Sum (page 110441) 0 32 8312 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110441x1_2 : Sum (page 110441) 32 32 (-6680) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110441x2_3 : Sum (page 110441) 64 7 3088 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110441x1_3 : Sum (page 110441) 32 39 (-3592) := join (a:=32) (n:=32) (m:=7) (z:=(-6680)) (w:=3088) p110441x1_2 p110441x2_3
private theorem p110441x0_3 : Sum (page 110441) 0 71 4720 := join (a:=0) (n:=32) (m:=39) (z:=8312) (w:=(-3592)) p110441x0_1 p110441x1_3
private theorem r110441 : Mixed 110441 110442 := rect_one (certify (K:=124) (blocks:=71) (s:=(-255)) (t:=4720) (by decide +kernel) s110441x0_1 p110441x0_3 (by decide +kernel))
private theorem g110441 : Mixed 110442 110459 := from_sparse (skip_interval (n:=17) (w:=0x20d8200a02038100602088402602018116602) (by decide +kernel))
private theorem s110459x0_1 : Sum (candidate 110459) 1 124 (-244) := checked (by decide +kernel)
private theorem p110459x0_1 : Sum (page 110459) 0 32 8295 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110459x1_2 : Sum (page 110459) 32 32 (-6683) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110459x2_3 : Sum (page 110459) 64 7 3097 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110459x1_3 : Sum (page 110459) 32 39 (-3586) := join (a:=32) (n:=32) (m:=7) (z:=(-6683)) (w:=3097) p110459x1_2 p110459x2_3
private theorem p110459x0_3 : Sum (page 110459) 0 71 4709 := join (a:=0) (n:=32) (m:=39) (z:=8295) (w:=(-3586)) p110459x0_1 p110459x1_3
private theorem r110459 : Mixed 110459 110460 := rect_one (certify (K:=124) (blocks:=71) (s:=(-244)) (t:=4709) (by decide +kernel) s110459x0_1 p110459x0_3 (by decide +kernel))
private theorem g110459 : Mixed 110460 110477 := from_sparse (skip_interval (n:=17) (w:=0x404808a6081e8080604038080a80018081a04) (by decide +kernel))
private theorem s110477x0_1 : Sum (candidate 110477) 1 124 (-268) := checked (by decide +kernel)
private theorem p110477x0_1 : Sum (page 110477) 0 32 8301 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110477x1_2 : Sum (page 110477) 32 32 (-6659) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110477x2_3 : Sum (page 110477) 64 7 3091 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110477x1_3 : Sum (page 110477) 32 39 (-3568) := join (a:=32) (n:=32) (m:=7) (z:=(-6659)) (w:=3091) p110477x1_2 p110477x2_3
private theorem p110477x0_3 : Sum (page 110477) 0 71 4733 := join (a:=0) (n:=32) (m:=39) (z:=8301) (w:=(-3568)) p110477x0_1 p110477x1_3
private theorem r110477 : Mixed 110477 110478 := rect_one (certify (K:=124) (blocks:=71) (s:=(-268)) (t:=4733) (by decide +kernel) s110477x0_1 p110477x0_3 (by decide +kernel))
private theorem g110477 : Mixed 110478 110479 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s110479x0_1 : Sum (candidate 110479) 1 124 (-282) := checked (by decide +kernel)
private theorem p110479x0_1 : Sum (page 110479) 0 32 8307 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110479x1_2 : Sum (page 110479) 32 32 (-6651) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110479x2_3 : Sum (page 110479) 64 7 3091 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110479x1_3 : Sum (page 110479) 32 39 (-3560) := join (a:=32) (n:=32) (m:=7) (z:=(-6651)) (w:=3091) p110479x1_2 p110479x2_3
private theorem p110479x0_3 : Sum (page 110479) 0 71 4747 := join (a:=0) (n:=32) (m:=39) (z:=8307) (w:=(-3560)) p110479x0_1 p110479x1_3
private theorem r110479 : Mixed 110479 110480 := rect_one (certify (K:=124) (blocks:=71) (s:=(-282)) (t:=4747) (by decide +kernel) s110479x0_1 p110479x0_3 (by decide +kernel))
private theorem g110479 : Mixed 110480 110491 := from_sparse (skip_interval (n:=11) (w:=0xa7208018080a04088080610) (by decide +kernel))
private theorem s110491x0_1 : Sum (candidate 110491) 1 124 (-310) := checked (by decide +kernel)
private theorem p110491x0_1 : Sum (page 110491) 0 32 8341 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110491x1_2 : Sum (page 110491) 32 32 (-6659) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110491x2_3 : Sum (page 110491) 64 7 3093 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110491x1_3 : Sum (page 110491) 32 39 (-3566) := join (a:=32) (n:=32) (m:=7) (z:=(-6659)) (w:=3093) p110491x1_2 p110491x2_3
private theorem p110491x0_3 : Sum (page 110491) 0 71 4775 := join (a:=0) (n:=32) (m:=39) (z:=8341) (w:=(-3566)) p110491x0_1 p110491x1_3
private theorem r110491 : Mixed 110491 110492 := rect_one (certify (K:=124) (blocks:=71) (s:=(-310)) (t:=4775) (by decide +kernel) s110491x0_1 p110491x0_3 (by decide +kernel))
private theorem g110491 : Mixed 110492 110501 := from_sparse (skip_interval (n:=9) (w:=0x4018085e20028081204) (by decide +kernel))
private theorem s110501x0_1 : Sum (candidate 110501) 1 124 (-320) := checked (by decide +kernel)
private theorem p110501x0_1 : Sum (page 110501) 0 32 8351 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110501x1_2 : Sum (page 110501) 32 32 (-6654) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110501x2_3 : Sum (page 110501) 64 7 3088 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110501x1_3 : Sum (page 110501) 32 39 (-3566) := join (a:=32) (n:=32) (m:=7) (z:=(-6654)) (w:=3088) p110501x1_2 p110501x2_3
private theorem p110501x0_3 : Sum (page 110501) 0 71 4785 := join (a:=0) (n:=32) (m:=39) (z:=8351) (w:=(-3566)) p110501x0_1 p110501x1_3
private theorem r110501 : Mixed 110501 110502 := rect_one (certify (K:=124) (blocks:=71) (s:=(-320)) (t:=4785) (by decide +kernel) s110501x0_1 p110501x0_3 (by decide +kernel))
private theorem g110501 : Mixed 110502 110503 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s110503x0_1 : Sum (candidate 110503) 1 124 (-314) := checked (by decide +kernel)
private theorem p110503x0_1 : Sum (page 110503) 0 32 8349 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110503x1_2 : Sum (page 110503) 32 32 (-6656) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110503x2_3 : Sum (page 110503) 64 7 3086 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110503x1_3 : Sum (page 110503) 32 39 (-3570) := join (a:=32) (n:=32) (m:=7) (z:=(-6656)) (w:=3086) p110503x1_2 p110503x2_3
private theorem p110503x0_3 : Sum (page 110503) 0 71 4779 := join (a:=0) (n:=32) (m:=39) (z:=8349) (w:=(-3570)) p110503x0_1 p110503x1_3
private theorem r110503 : Mixed 110503 110504 := rect_one (certify (K:=124) (blocks:=71) (s:=(-314)) (t:=4779) (by decide +kernel) s110503x0_1 p110503x0_3 (by decide +kernel))
private theorem g110503 : Mixed 110504 110527 := from_sparse (skip_interval (n:=23) (w:=0x83204018089e080e8080604028081a100d8080e041d8080608) (by decide +kernel))
private theorem s110527x0_1 : Sum (candidate 110527) 1 124 (-391) := checked (by decide +kernel)
private theorem p110527x0_1 : Sum (page 110527) 0 32 8375 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110527x1_2 : Sum (page 110527) 32 32 (-6608) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110527x2_3 : Sum (page 110527) 64 7 3089 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110527x1_3 : Sum (page 110527) 32 39 (-3519) := join (a:=32) (n:=32) (m:=7) (z:=(-6608)) (w:=3089) p110527x1_2 p110527x2_3
private theorem p110527x0_3 : Sum (page 110527) 0 71 4856 := join (a:=0) (n:=32) (m:=39) (z:=8375) (w:=(-3519)) p110527x0_1 p110527x1_3
private theorem r110527 : Mixed 110527 110528 := rect_one (certify (K:=124) (blocks:=71) (s:=(-391)) (t:=4856) (by decide +kernel) s110527x0_1 p110527x0_3 (by decide +kernel))
private theorem g110527 : Mixed 110528 110533 := from_sparse (skip_interval (n:=5) (w:=0x4358081240) (by decide +kernel))
private theorem s110533x0_1 : Sum (candidate 110533) 1 124 (-379) := checked (by decide +kernel)
private theorem p110533x0_1 : Sum (page 110533) 0 32 8373 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110533x1_2 : Sum (page 110533) 32 32 (-6616) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110533x2_3 : Sum (page 110533) 64 7 3087 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110533x1_3 : Sum (page 110533) 32 39 (-3529) := join (a:=32) (n:=32) (m:=7) (z:=(-6616)) (w:=3087) p110533x1_2 p110533x2_3
private theorem p110533x0_3 : Sum (page 110533) 0 71 4844 := join (a:=0) (n:=32) (m:=39) (z:=8373) (w:=(-3529)) p110533x0_1 p110533x1_3
private theorem r110533 : Mixed 110533 110534 := rect_one (certify (K:=124) (blocks:=71) (s:=(-379)) (t:=4844) (by decide +kernel) s110533x0_1 p110533x0_3 (by decide +kernel))
private theorem g110533 : Mixed 110534 110543 := from_sparse (skip_interval (n:=9) (w:=0x2018101602038200602) (by decide +kernel))
private theorem s110543x0_1 : Sum (candidate 110543) 1 124 (-348) := checked (by decide +kernel)
private theorem p110543x0_1 : Sum (page 110543) 0 32 8347 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110543x1_2 : Sum (page 110543) 32 32 (-6621) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110543x2_3 : Sum (page 110543) 64 7 3087 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110543x1_3 : Sum (page 110543) 32 39 (-3534) := join (a:=32) (n:=32) (m:=7) (z:=(-6621)) (w:=3087) p110543x1_2 p110543x2_3
private theorem p110543x0_3 : Sum (page 110543) 0 71 4813 := join (a:=0) (n:=32) (m:=39) (z:=8347) (w:=(-3534)) p110543x0_1 p110543x1_3
private theorem r110543 : Mixed 110543 110544 := rect_one (certify (K:=124) (blocks:=71) (s:=(-348)) (t:=4813) (by decide +kernel) s110543x0_1 p110543x0_3 (by decide +kernel))
private theorem g110543 : Mixed 110544 110557 := from_sparse (skip_interval (n:=13) (w:=0x402808060803809c604048080a10) (by decide +kernel))
private theorem s110557x0_1 : Sum (candidate 110557) 1 124 (-319) := checked (by decide +kernel)
private theorem p110557x0_1 : Sum (page 110557) 0 32 8334 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110557x1_2 : Sum (page 110557) 32 32 (-6634) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110557x2_3 : Sum (page 110557) 64 7 3084 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110557x1_3 : Sum (page 110557) 32 39 (-3550) := join (a:=32) (n:=32) (m:=7) (z:=(-6634)) (w:=3084) p110557x1_2 p110557x2_3
private theorem p110557x0_3 : Sum (page 110557) 0 71 4784 := join (a:=0) (n:=32) (m:=39) (z:=8334) (w:=(-3550)) p110557x0_1 p110557x1_3
private theorem r110557 : Mixed 110557 110558 := rect_one (certify (K:=124) (blocks:=71) (s:=(-319)) (t:=4784) (by decide +kernel) s110557x0_1 p110557x0_3 (by decide +kernel))
private theorem g110557 : Mixed 110558 110563 := from_sparse (skip_interval (n:=5) (w:=0x2058800602) (by decide +kernel))
private theorem s110563x0_1 : Sum (candidate 110563) 1 124 (-306) := checked (by decide +kernel)
private theorem p110563x0_1 : Sum (page 110563) 0 32 8332 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110563x1_2 : Sum (page 110563) 32 32 (-6654) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110563x2_3 : Sum (page 110563) 64 7 3093 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110563x1_3 : Sum (page 110563) 32 39 (-3561) := join (a:=32) (n:=32) (m:=7) (z:=(-6654)) (w:=3093) p110563x1_2 p110563x2_3
private theorem p110563x0_3 : Sum (page 110563) 0 71 4771 := join (a:=0) (n:=32) (m:=39) (z:=8332) (w:=(-3561)) p110563x0_1 p110563x1_3
private theorem r110563 : Mixed 110563 110564 := rect_one (certify (K:=124) (blocks:=71) (s:=(-306)) (t:=4771) (by decide +kernel) s110563x0_1 p110563x0_3 (by decide +kernel))
private theorem g110563 : Mixed 110564 110567 := from_sparse (skip_interval (n:=3) (w:=0x9e604) (by decide +kernel))
private theorem s110567x0_1 : Sum (candidate 110567) 1 124 (-306) := checked (by decide +kernel)
private theorem p110567x0_1 : Sum (page 110567) 0 32 8346 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110567x1_2 : Sum (page 110567) 32 32 (-6665) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110567x2_3 : Sum (page 110567) 64 7 3090 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110567x1_3 : Sum (page 110567) 32 39 (-3575) := join (a:=32) (n:=32) (m:=7) (z:=(-6665)) (w:=3090) p110567x1_2 p110567x2_3
private theorem p110567x0_3 : Sum (page 110567) 0 71 4771 := join (a:=0) (n:=32) (m:=39) (z:=8346) (w:=(-3575)) p110567x0_1 p110567x1_3
private theorem r110567 : Mixed 110567 110568 := rect_one (certify (K:=124) (blocks:=71) (s:=(-306)) (t:=4771) (by decide +kernel) s110567x0_1 p110567x0_3 (by decide +kernel))
private theorem g110567 : Mixed 110568 110569 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s110569x0_1 : Sum (candidate 110569) 1 124 (-305) := checked (by decide +kernel)
private theorem p110569x0_1 : Sum (page 110569) 0 32 8343 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110569x1_2 : Sum (page 110569) 32 32 (-6661) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110569x2_3 : Sum (page 110569) 64 7 3088 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110569x1_3 : Sum (page 110569) 32 39 (-3573) := join (a:=32) (n:=32) (m:=7) (z:=(-6661)) (w:=3088) p110569x1_2 p110569x2_3
private theorem p110569x0_3 : Sum (page 110569) 0 71 4770 := join (a:=0) (n:=32) (m:=39) (z:=8343) (w:=(-3573)) p110569x0_1 p110569x1_3
private theorem r110569 : Mixed 110569 110570 := rect_one (certify (K:=124) (blocks:=71) (s:=(-305)) (t:=4770) (by decide +kernel) s110569x0_1 p110569x0_3 (by decide +kernel))
private theorem g110569 : Mixed 110570 110573 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s110573x0_1 : Sum (candidate 110573) 1 124 (-306) := checked (by decide +kernel)
private theorem p110573x0_1 : Sum (page 110573) 0 32 8331 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110573x1_2 : Sum (page 110573) 32 32 (-6653) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110573x2_3 : Sum (page 110573) 64 7 3093 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110573x1_3 : Sum (page 110573) 32 39 (-3560) := join (a:=32) (n:=32) (m:=7) (z:=(-6653)) (w:=3093) p110573x1_2 p110573x2_3
private theorem p110573x0_3 : Sum (page 110573) 0 71 4771 := join (a:=0) (n:=32) (m:=39) (z:=8331) (w:=(-3560)) p110573x0_1 p110573x1_3
private theorem r110573 : Mixed 110573 110574 := rect_one (certify (K:=124) (blocks:=71) (s:=(-306)) (t:=4771) (by decide +kernel) s110573x0_1 p110573x0_3 (by decide +kernel))
private theorem g110573 : Mixed 110574 110581 := from_sparse (skip_interval (n:=7) (w:=0x100e02018403202) (by decide +kernel))
private theorem h0_1 : Mixed 109937 109938 := r109937
private theorem h1_2 : Mixed 109938 109943 := g109937
private theorem h2_3 : Mixed 109943 109944 := r109943
private theorem h1_3 : Mixed 109938 109944 := mixed_join (b:=109943) h1_2 h2_3
private theorem h0_3 : Mixed 109937 109944 := mixed_join (b:=109938) h0_1 h1_3
private theorem h3_4 : Mixed 109944 109961 := g109943
private theorem h4_5 : Mixed 109961 109962 := r109961
private theorem h5_6 : Mixed 109962 109987 := g109961
private theorem h4_6 : Mixed 109961 109987 := mixed_join (b:=109962) h4_5 h5_6
private theorem h3_6 : Mixed 109944 109987 := mixed_join (b:=109961) h3_4 h4_6
private theorem h0_6 : Mixed 109937 109987 := mixed_join (b:=109944) h0_3 h3_6
private theorem h6_7 : Mixed 109987 109988 := r109987
private theorem h7_8 : Mixed 109988 110017 := g109987
private theorem h8_9 : Mixed 110017 110018 := r110017
private theorem h7_9 : Mixed 109988 110018 := mixed_join (b:=110017) h7_8 h8_9
private theorem h6_9 : Mixed 109987 110018 := mixed_join (b:=109988) h6_7 h7_9
private theorem h9_10 : Mixed 110018 110023 := g110017
private theorem h10_11 : Mixed 110023 110024 := r110023
private theorem h11_12 : Mixed 110024 110039 := g110023
private theorem h10_12 : Mixed 110023 110039 := mixed_join (b:=110024) h10_11 h11_12
private theorem h9_12 : Mixed 110018 110039 := mixed_join (b:=110023) h9_10 h10_12
private theorem h6_12 : Mixed 109987 110039 := mixed_join (b:=110018) h6_9 h9_12
private theorem h0_12 : Mixed 109937 110039 := mixed_join (b:=109987) h0_6 h6_12
private theorem h12_13 : Mixed 110039 110040 := r110039
private theorem h13_14 : Mixed 110040 110051 := g110039
private theorem h14_15 : Mixed 110051 110052 := r110051
private theorem h13_15 : Mixed 110040 110052 := mixed_join (b:=110051) h13_14 h14_15
private theorem h12_15 : Mixed 110039 110052 := mixed_join (b:=110040) h12_13 h13_15
private theorem h15_16 : Mixed 110052 110059 := g110051
private theorem h16_17 : Mixed 110059 110060 := r110059
private theorem h17_18 : Mixed 110060 110063 := g110059
private theorem h16_18 : Mixed 110059 110063 := mixed_join (b:=110060) h16_17 h17_18
private theorem h15_18 : Mixed 110052 110063 := mixed_join (b:=110059) h15_16 h16_18
private theorem h12_18 : Mixed 110039 110063 := mixed_join (b:=110052) h12_15 h15_18
private theorem h18_19 : Mixed 110063 110064 := r110063
private theorem h19_20 : Mixed 110064 110069 := g110063
private theorem h20_21 : Mixed 110069 110070 := r110069
private theorem h19_21 : Mixed 110064 110070 := mixed_join (b:=110069) h19_20 h20_21
private theorem h18_21 : Mixed 110063 110070 := mixed_join (b:=110064) h18_19 h19_21
private theorem h21_22 : Mixed 110070 110083 := g110069
private theorem h22_23 : Mixed 110083 110084 := r110083
private theorem h23_24 : Mixed 110084 110119 := g110083
private theorem h22_24 : Mixed 110083 110119 := mixed_join (b:=110084) h22_23 h23_24
private theorem h21_24 : Mixed 110070 110119 := mixed_join (b:=110083) h21_22 h22_24
private theorem h18_24 : Mixed 110063 110119 := mixed_join (b:=110070) h18_21 h21_24
private theorem h12_24 : Mixed 110039 110119 := mixed_join (b:=110063) h12_18 h18_24
private theorem h0_24 : Mixed 109937 110119 := mixed_join (b:=110039) h0_12 h12_24
private theorem h24_25 : Mixed 110119 110120 := r110119
private theorem h25_26 : Mixed 110120 110129 := g110119
private theorem h26_27 : Mixed 110129 110130 := r110129
private theorem h25_27 : Mixed 110120 110130 := mixed_join (b:=110129) h25_26 h26_27
private theorem h24_27 : Mixed 110119 110130 := mixed_join (b:=110120) h24_25 h25_27
private theorem h27_28 : Mixed 110130 110161 := g110129
private theorem h28_29 : Mixed 110161 110162 := r110161
private theorem h29_30 : Mixed 110162 110183 := g110161
private theorem h28_30 : Mixed 110161 110183 := mixed_join (b:=110162) h28_29 h29_30
private theorem h27_30 : Mixed 110130 110183 := mixed_join (b:=110161) h27_28 h28_30
private theorem h24_30 : Mixed 110119 110183 := mixed_join (b:=110130) h24_27 h27_30
private theorem h30_31 : Mixed 110183 110184 := r110183
private theorem h31_32 : Mixed 110184 110221 := g110183
private theorem h32_33 : Mixed 110221 110222 := r110221
private theorem h31_33 : Mixed 110184 110222 := mixed_join (b:=110221) h31_32 h32_33
private theorem h30_33 : Mixed 110183 110222 := mixed_join (b:=110184) h30_31 h31_33
private theorem h33_34 : Mixed 110222 110233 := g110221
private theorem h34_35 : Mixed 110233 110234 := r110233
private theorem h35_36 : Mixed 110234 110237 := g110233
private theorem h34_36 : Mixed 110233 110237 := mixed_join (b:=110234) h34_35 h35_36
private theorem h33_36 : Mixed 110222 110237 := mixed_join (b:=110233) h33_34 h34_36
private theorem h30_36 : Mixed 110183 110237 := mixed_join (b:=110222) h30_33 h33_36
private theorem h24_36 : Mixed 110119 110237 := mixed_join (b:=110183) h24_30 h30_36
private theorem h36_37 : Mixed 110237 110238 := r110237
private theorem h37_38 : Mixed 110238 110251 := g110237
private theorem h38_39 : Mixed 110251 110252 := r110251
private theorem h37_39 : Mixed 110238 110252 := mixed_join (b:=110251) h37_38 h38_39
private theorem h36_39 : Mixed 110237 110252 := mixed_join (b:=110238) h36_37 h37_39
private theorem h39_40 : Mixed 110252 110261 := g110251
private theorem h40_41 : Mixed 110261 110262 := r110261
private theorem h41_42 : Mixed 110262 110269 := g110261
private theorem h40_42 : Mixed 110261 110269 := mixed_join (b:=110262) h40_41 h41_42
private theorem h39_42 : Mixed 110252 110269 := mixed_join (b:=110261) h39_40 h40_42
private theorem h36_42 : Mixed 110237 110269 := mixed_join (b:=110252) h36_39 h39_42
private theorem h42_43 : Mixed 110269 110270 := r110269
private theorem h43_44 : Mixed 110270 110273 := g110269
private theorem h44_45 : Mixed 110273 110274 := r110273
private theorem h43_45 : Mixed 110270 110274 := mixed_join (b:=110273) h43_44 h44_45
private theorem h42_45 : Mixed 110269 110274 := mixed_join (b:=110270) h42_43 h43_45
private theorem h45_46 : Mixed 110274 110281 := g110273
private theorem h46_47 : Mixed 110281 110282 := r110281
private theorem h47_48 : Mixed 110282 110291 := g110281
private theorem h46_48 : Mixed 110281 110291 := mixed_join (b:=110282) h46_47 h47_48
private theorem h45_48 : Mixed 110274 110291 := mixed_join (b:=110281) h45_46 h46_48
private theorem h42_48 : Mixed 110269 110291 := mixed_join (b:=110274) h42_45 h45_48
private theorem h36_48 : Mixed 110237 110291 := mixed_join (b:=110269) h36_42 h42_48
private theorem h24_48 : Mixed 110119 110291 := mixed_join (b:=110237) h24_36 h36_48
private theorem h0_48 : Mixed 109937 110291 := mixed_join (b:=110119) h0_24 h24_48
private theorem h48_49 : Mixed 110291 110292 := r110291
private theorem h49_50 : Mixed 110292 110311 := g110291
private theorem h50_51 : Mixed 110311 110312 := r110311
private theorem h49_51 : Mixed 110292 110312 := mixed_join (b:=110311) h49_50 h50_51
private theorem h48_51 : Mixed 110291 110312 := mixed_join (b:=110292) h48_49 h49_51
private theorem h51_52 : Mixed 110312 110321 := g110311
private theorem h52_53 : Mixed 110321 110322 := r110321
private theorem h53_54 : Mixed 110322 110323 := g110321
private theorem h52_54 : Mixed 110321 110323 := mixed_join (b:=110322) h52_53 h53_54
private theorem h51_54 : Mixed 110312 110323 := mixed_join (b:=110321) h51_52 h52_54
private theorem h48_54 : Mixed 110291 110323 := mixed_join (b:=110312) h48_51 h51_54
private theorem h54_55 : Mixed 110323 110324 := r110323
private theorem h55_56 : Mixed 110324 110339 := g110323
private theorem h56_57 : Mixed 110339 110340 := r110339
private theorem h55_57 : Mixed 110324 110340 := mixed_join (b:=110339) h55_56 h56_57
private theorem h54_57 : Mixed 110323 110340 := mixed_join (b:=110324) h54_55 h55_57
private theorem h57_58 : Mixed 110340 110359 := g110339
private theorem h58_59 : Mixed 110359 110360 := r110359
private theorem h59_60 : Mixed 110360 110419 := g110359
private theorem h58_60 : Mixed 110359 110419 := mixed_join (b:=110360) h58_59 h59_60
private theorem h57_60 : Mixed 110340 110419 := mixed_join (b:=110359) h57_58 h58_60
private theorem h54_60 : Mixed 110323 110419 := mixed_join (b:=110340) h54_57 h57_60
private theorem h48_60 : Mixed 110291 110419 := mixed_join (b:=110323) h48_54 h54_60
private theorem h60_61 : Mixed 110419 110420 := r110419
private theorem h61_62 : Mixed 110420 110431 := g110419
private theorem h62_63 : Mixed 110431 110432 := r110431
private theorem h61_63 : Mixed 110420 110432 := mixed_join (b:=110431) h61_62 h62_63
private theorem h60_63 : Mixed 110419 110432 := mixed_join (b:=110420) h60_61 h61_63
private theorem h63_64 : Mixed 110432 110437 := g110431
private theorem h64_65 : Mixed 110437 110438 := r110437
private theorem h65_66 : Mixed 110438 110441 := g110437
private theorem h64_66 : Mixed 110437 110441 := mixed_join (b:=110438) h64_65 h65_66
private theorem h63_66 : Mixed 110432 110441 := mixed_join (b:=110437) h63_64 h64_66
private theorem h60_66 : Mixed 110419 110441 := mixed_join (b:=110432) h60_63 h63_66
private theorem h66_67 : Mixed 110441 110442 := r110441
private theorem h67_68 : Mixed 110442 110459 := g110441
private theorem h68_69 : Mixed 110459 110460 := r110459
private theorem h67_69 : Mixed 110442 110460 := mixed_join (b:=110459) h67_68 h68_69
private theorem h66_69 : Mixed 110441 110460 := mixed_join (b:=110442) h66_67 h67_69
private theorem h69_70 : Mixed 110460 110477 := g110459
private theorem h70_71 : Mixed 110477 110478 := r110477
private theorem h71_72 : Mixed 110478 110479 := g110477
private theorem h70_72 : Mixed 110477 110479 := mixed_join (b:=110478) h70_71 h71_72
private theorem h69_72 : Mixed 110460 110479 := mixed_join (b:=110477) h69_70 h70_72
private theorem h66_72 : Mixed 110441 110479 := mixed_join (b:=110460) h66_69 h69_72
private theorem h60_72 : Mixed 110419 110479 := mixed_join (b:=110441) h60_66 h66_72
private theorem h48_72 : Mixed 110291 110479 := mixed_join (b:=110419) h48_60 h60_72
private theorem h72_73 : Mixed 110479 110480 := r110479
private theorem h73_74 : Mixed 110480 110491 := g110479
private theorem h74_75 : Mixed 110491 110492 := r110491
private theorem h73_75 : Mixed 110480 110492 := mixed_join (b:=110491) h73_74 h74_75
private theorem h72_75 : Mixed 110479 110492 := mixed_join (b:=110480) h72_73 h73_75
private theorem h75_76 : Mixed 110492 110501 := g110491
private theorem h76_77 : Mixed 110501 110502 := r110501
private theorem h77_78 : Mixed 110502 110503 := g110501
private theorem h76_78 : Mixed 110501 110503 := mixed_join (b:=110502) h76_77 h77_78
private theorem h75_78 : Mixed 110492 110503 := mixed_join (b:=110501) h75_76 h76_78
private theorem h72_78 : Mixed 110479 110503 := mixed_join (b:=110492) h72_75 h75_78
private theorem h78_79 : Mixed 110503 110504 := r110503
private theorem h79_80 : Mixed 110504 110527 := g110503
private theorem h80_81 : Mixed 110527 110528 := r110527
private theorem h79_81 : Mixed 110504 110528 := mixed_join (b:=110527) h79_80 h80_81
private theorem h78_81 : Mixed 110503 110528 := mixed_join (b:=110504) h78_79 h79_81
private theorem h81_82 : Mixed 110528 110533 := g110527
private theorem h82_83 : Mixed 110533 110534 := r110533
private theorem h83_84 : Mixed 110534 110543 := g110533
private theorem h82_84 : Mixed 110533 110543 := mixed_join (b:=110534) h82_83 h83_84
private theorem h81_84 : Mixed 110528 110543 := mixed_join (b:=110533) h81_82 h82_84
private theorem h78_84 : Mixed 110503 110543 := mixed_join (b:=110528) h78_81 h81_84
private theorem h72_84 : Mixed 110479 110543 := mixed_join (b:=110503) h72_78 h78_84
private theorem h84_85 : Mixed 110543 110544 := r110543
private theorem h85_86 : Mixed 110544 110557 := g110543
private theorem h86_87 : Mixed 110557 110558 := r110557
private theorem h85_87 : Mixed 110544 110558 := mixed_join (b:=110557) h85_86 h86_87
private theorem h84_87 : Mixed 110543 110558 := mixed_join (b:=110544) h84_85 h85_87
private theorem h87_88 : Mixed 110558 110563 := g110557
private theorem h88_89 : Mixed 110563 110564 := r110563
private theorem h89_90 : Mixed 110564 110567 := g110563
private theorem h88_90 : Mixed 110563 110567 := mixed_join (b:=110564) h88_89 h89_90
private theorem h87_90 : Mixed 110558 110567 := mixed_join (b:=110563) h87_88 h88_90
private theorem h84_90 : Mixed 110543 110567 := mixed_join (b:=110558) h84_87 h87_90
private theorem h90_91 : Mixed 110567 110568 := r110567
private theorem h91_92 : Mixed 110568 110569 := g110567
private theorem h92_93 : Mixed 110569 110570 := r110569
private theorem h91_93 : Mixed 110568 110570 := mixed_join (b:=110569) h91_92 h92_93
private theorem h90_93 : Mixed 110567 110570 := mixed_join (b:=110568) h90_91 h91_93
private theorem h93_94 : Mixed 110570 110573 := g110569
private theorem h94_95 : Mixed 110573 110574 := r110573
private theorem h95_96 : Mixed 110574 110581 := g110573
private theorem h94_96 : Mixed 110573 110581 := mixed_join (b:=110574) h94_95 h95_96
private theorem h93_96 : Mixed 110570 110581 := mixed_join (b:=110573) h93_94 h94_96
private theorem h90_96 : Mixed 110567 110581 := mixed_join (b:=110570) h90_93 h93_96
private theorem h84_96 : Mixed 110543 110581 := mixed_join (b:=110567) h84_90 h90_96
private theorem h72_96 : Mixed 110479 110581 := mixed_join (b:=110543) h72_84 h84_96
private theorem h48_96 : Mixed 110291 110581 := mixed_join (b:=110479) h48_72 h72_96
private theorem h0_96 : Mixed 109937 110581 := mixed_join (b:=110291) h0_48 h48_96
public theorem rows : Mixed 109937 110581 := h0_96
end ButheNumeric.Rect.RectGroup220
