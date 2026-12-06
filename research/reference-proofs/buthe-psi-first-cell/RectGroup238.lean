module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup238
private theorem s120103x0_1 : Sum (candidate 120103) 1 119 21 := checked (by decide +kernel)
private theorem p120103x0_1 : Sum (page 120103) 0 32 7648 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120103x1_2 : Sum (page 120103) 32 32 (-6152) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120103x2_3 : Sum (page 120103) 64 4 9432 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120103x1_3 : Sum (page 120103) 32 36 3280 := join (a:=32) (n:=32) (m:=4) (z:=(-6152)) (w:=9432) p120103x1_2 p120103x2_3
private theorem p120103x0_3 : Sum (page 120103) 0 68 10928 := join (a:=0) (n:=32) (m:=36) (z:=7648) (w:=3280) p120103x0_1 p120103x1_3
private theorem r120103 : Mixed 120103 120104 := rect_one (certify (K:=119) (blocks:=68) (s:=21) (t:=10928) (by decide +kernel) s120103x0_1 p120103x0_3 (by decide +kernel))
private theorem g120103 : Mixed 120104 120121 := from_sparse (skip_interval (n:=17) (w:=0x8388080604028080e10018081604068081208) (by decide +kernel))
private theorem s120121x0_1 : Sum (candidate 120121) 1 119 (-4) := checked (by decide +kernel)
private theorem p120121x0_1 : Sum (page 120121) 0 32 7691 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120121x1_2 : Sum (page 120121) 32 32 (-6161) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120121x2_3 : Sum (page 120121) 64 4 9423 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120121x1_3 : Sum (page 120121) 32 36 3262 := join (a:=32) (n:=32) (m:=4) (z:=(-6161)) (w:=9423) p120121x1_2 p120121x2_3
private theorem p120121x0_3 : Sum (page 120121) 0 68 10953 := join (a:=0) (n:=32) (m:=36) (z:=7691) (w:=3262) p120121x0_1 p120121x1_3
private theorem r120121 : Mixed 120121 120122 := rect_one (certify (K:=119) (blocks:=68) (s:=(-4)) (t:=10953) (by decide +kernel) s120121x0_1 p120121x0_3 (by decide +kernel))
private theorem g120121 : Mixed 120122 120157 := from_sparse (skip_interval (n:=35) (w:=0x100a02018206a02448100602028427a02048102202098200602068101602019000e023e810a202) (by decide +kernel))
private theorem s120157x0_1 : Sum (candidate 120157) 1 119 26 := checked (by decide +kernel)
private theorem p120157x0_1 : Sum (page 120157) 0 32 7634 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120157x1_2 : Sum (page 120157) 32 32 (-6134) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120157x2_3 : Sum (page 120157) 64 4 9423 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120157x1_3 : Sum (page 120157) 32 36 3289 := join (a:=32) (n:=32) (m:=4) (z:=(-6134)) (w:=9423) p120157x1_2 p120157x2_3
private theorem p120157x0_3 : Sum (page 120157) 0 68 10923 := join (a:=0) (n:=32) (m:=36) (z:=7634) (w:=3289) p120157x0_1 p120157x1_3
private theorem r120157 : Mixed 120157 120158 := rect_one (certify (K:=119) (blocks:=68) (s:=26) (t:=10923) (by decide +kernel) s120157x0_1 p120157x0_3 (by decide +kernel))
private theorem g120157 : Mixed 120158 120163 := from_sparse (skip_interval (n:=5) (w:=0x2358801202) (by decide +kernel))
private theorem s120163x0_1 : Sum (candidate 120163) 1 119 50 := checked (by decide +kernel)
private theorem p120163x0_1 : Sum (page 120163) 0 32 7620 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120163x1_2 : Sum (page 120163) 32 32 (-6142) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120163x2_3 : Sum (page 120163) 64 4 9421 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120163x1_3 : Sum (page 120163) 32 36 3279 := join (a:=32) (n:=32) (m:=4) (z:=(-6142)) (w:=9421) p120163x1_2 p120163x2_3
private theorem p120163x0_3 : Sum (page 120163) 0 68 10899 := join (a:=0) (n:=32) (m:=36) (z:=7620) (w:=3279) p120163x0_1 p120163x1_3
private theorem r120163 : Mixed 120163 120164 := rect_one (certify (K:=119) (blocks:=68) (s:=50) (t:=10899) (by decide +kernel) s120163x0_1 p120163x0_3 (by decide +kernel))
private theorem g120163 : Mixed 120164 120167 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s120167x0_1 : Sum (candidate 120167) 1 119 46 := checked (by decide +kernel)
private theorem p120167x0_1 : Sum (page 120167) 0 32 7626 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120167x1_2 : Sum (page 120167) 32 32 (-6142) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120167x2_3 : Sum (page 120167) 64 4 9419 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120167x1_3 : Sum (page 120167) 32 36 3277 := join (a:=32) (n:=32) (m:=4) (z:=(-6142)) (w:=9419) p120167x1_2 p120167x2_3
private theorem p120167x0_3 : Sum (page 120167) 0 68 10903 := join (a:=0) (n:=32) (m:=36) (z:=7626) (w:=3277) p120167x0_1 p120167x1_3
private theorem r120167 : Mixed 120167 120168 := rect_one (certify (K:=119) (blocks:=68) (s:=46) (t:=10903) (by decide +kernel) s120167x0_1 p120167x0_3 (by decide +kernel))
private theorem g120167 : Mixed 120168 120181 := from_sparse (skip_interval (n:=13) (w:=0x41780836100c8082204018080e08) (by decide +kernel))
private theorem s120181x0_1 : Sum (candidate 120181) 1 119 28 := checked (by decide +kernel)
private theorem p120181x0_1 : Sum (page 120181) 0 32 7638 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120181x1_2 : Sum (page 120181) 32 32 (-6135) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120181x2_3 : Sum (page 120181) 64 4 9418 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120181x1_3 : Sum (page 120181) 32 36 3283 := join (a:=32) (n:=32) (m:=4) (z:=(-6135)) (w:=9418) p120181x1_2 p120181x2_3
private theorem p120181x0_3 : Sum (page 120181) 0 68 10921 := join (a:=0) (n:=32) (m:=36) (z:=7638) (w:=3283) p120181x0_1 p120181x1_3
private theorem r120181 : Mixed 120181 120182 := rect_one (certify (K:=119) (blocks:=68) (s:=28) (t:=10921) (by decide +kernel) s120181x0_1 p120181x0_3 (by decide +kernel))
private theorem g120181 : Mixed 120182 120193 := from_sparse (skip_interval (n:=11) (w:=0x2020e02018103e02028200602) (by decide +kernel))
private theorem s120193x0_1 : Sum (candidate 120193) 1 119 5 := checked (by decide +kernel)
private theorem p120193x0_1 : Sum (page 120193) 0 32 7660 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120193x1_2 : Sum (page 120193) 32 32 (-6137) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120193x2_3 : Sum (page 120193) 64 4 9421 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120193x1_3 : Sum (page 120193) 32 36 3284 := join (a:=32) (n:=32) (m:=4) (z:=(-6137)) (w:=9421) p120193x1_2 p120193x2_3
private theorem p120193x0_3 : Sum (page 120193) 0 68 10944 := join (a:=0) (n:=32) (m:=36) (z:=7660) (w:=3284) p120193x0_1 p120193x1_3
private theorem r120193 : Mixed 120193 120194 := rect_one (certify (K:=119) (blocks:=68) (s:=5) (t:=10944) (by decide +kernel) s120193x0_1 p120193x0_3 (by decide +kernel))
private theorem g120193 : Mixed 120194 120199 := from_sparse (skip_interval (n:=5) (w:=0x2188101202) (by decide +kernel))
private theorem s120199x0_1 : Sum (candidate 120199) 1 119 15 := checked (by decide +kernel)
private theorem p120199x0_1 : Sum (page 120199) 0 32 7669 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120199x1_2 : Sum (page 120199) 32 32 (-6159) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120199x2_3 : Sum (page 120199) 64 4 9424 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120199x1_3 : Sum (page 120199) 32 36 3265 := join (a:=32) (n:=32) (m:=4) (z:=(-6159)) (w:=9424) p120199x1_2 p120199x2_3
private theorem p120199x0_3 : Sum (page 120199) 0 68 10934 := join (a:=0) (n:=32) (m:=36) (z:=7669) (w:=3265) p120199x0_1 p120199x1_3
private theorem r120199 : Mixed 120199 120200 := rect_one (certify (K:=119) (blocks:=68) (s:=15) (t:=10934) (by decide +kernel) s120199x0_1 p120199x0_3 (by decide +kernel))
private theorem g120199 : Mixed 120200 120209 := from_sparse (skip_interval (n:=9) (w:=0x10018080a04238080608) (by decide +kernel))
private theorem s120209x0_1 : Sum (candidate 120209) 1 119 27 := checked (by decide +kernel)
private theorem p120209x0_1 : Sum (page 120209) 0 32 7662 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120209x1_2 : Sum (page 120209) 32 32 (-6159) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120209x2_3 : Sum (page 120209) 64 4 9419 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120209x1_3 : Sum (page 120209) 32 36 3260 := join (a:=32) (n:=32) (m:=4) (z:=(-6159)) (w:=9419) p120209x1_2 p120209x2_3
private theorem p120209x0_3 : Sum (page 120209) 0 68 10922 := join (a:=0) (n:=32) (m:=36) (z:=7662) (w:=3260) p120209x0_1 p120209x1_3
private theorem r120209 : Mixed 120209 120210 := rect_one (certify (K:=119) (blocks:=68) (s:=27) (t:=10922) (by decide +kernel) s120209x0_1 p120209x0_3 (by decide +kernel))
private theorem g120209 : Mixed 120210 120223 := from_sparse (skip_interval (n:=13) (w:=0x20b8100602778200a02048100e02) (by decide +kernel))
private theorem s120223x0_1 : Sum (candidate 120223) 1 119 55 := checked (by decide +kernel)
private theorem p120223x0_1 : Sum (page 120223) 0 32 7643 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120223x1_2 : Sum (page 120223) 32 32 (-6171) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120223x2_3 : Sum (page 120223) 64 4 9422 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120223x1_3 : Sum (page 120223) 32 36 3251 := join (a:=32) (n:=32) (m:=4) (z:=(-6171)) (w:=9422) p120223x1_2 p120223x2_3
private theorem p120223x0_3 : Sum (page 120223) 0 68 10894 := join (a:=0) (n:=32) (m:=36) (z:=7643) (w:=3251) p120223x0_1 p120223x1_3
private theorem r120223 : Mixed 120223 120224 := rect_one (certify (K:=119) (blocks:=68) (s:=55) (t:=10894) (by decide +kernel) s120223x0_1 p120223x0_3 (by decide +kernel))
private theorem g120223 : Mixed 120224 120233 := from_sparse (skip_interval (n:=9) (w:=0x80d809f604368080620) (by decide +kernel))
private theorem s120233x0_1 : Sum (candidate 120233) 1 119 52 := checked (by decide +kernel)
private theorem p120233x0_1 : Sum (page 120233) 0 32 7671 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120233x1_2 : Sum (page 120233) 32 32 (-6197) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120233x2_3 : Sum (page 120233) 64 4 9423 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120233x1_3 : Sum (page 120233) 32 36 3226 := join (a:=32) (n:=32) (m:=4) (z:=(-6197)) (w:=9423) p120233x1_2 p120233x2_3
private theorem p120233x0_3 : Sum (page 120233) 0 68 10897 := join (a:=0) (n:=32) (m:=36) (z:=7671) (w:=3226) p120233x0_1 p120233x1_3
private theorem r120233 : Mixed 120233 120234 := rect_one (certify (K:=119) (blocks:=68) (s:=52) (t:=10897) (by decide +kernel) s120233x0_1 p120233x0_3 (by decide +kernel))
private theorem g120233 : Mixed 120234 120247 := from_sparse (skip_interval (n:=13) (w:=0x2028100602058400e02018100a02) (by decide +kernel))
private theorem s120247x0_1 : Sum (candidate 120247) 1 119 26 := checked (by decide +kernel)
private theorem p120247x0_1 : Sum (page 120247) 0 32 7686 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120247x1_2 : Sum (page 120247) 32 32 (-6189) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120247x2_3 : Sum (page 120247) 64 4 9426 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120247x1_3 : Sum (page 120247) 32 36 3237 := join (a:=32) (n:=32) (m:=4) (z:=(-6189)) (w:=9426) p120247x1_2 p120247x2_3
private theorem p120247x0_3 : Sum (page 120247) 0 68 10923 := join (a:=0) (n:=32) (m:=36) (z:=7686) (w:=3237) p120247x0_1 p120247x1_3
private theorem r120247 : Mixed 120247 120248 := rect_one (certify (K:=119) (blocks:=68) (s:=26) (t:=10923) (by decide +kernel) s120247x0_1 p120247x0_3 (by decide +kernel))
private theorem g120247 : Mixed 120248 120277 := from_sparse (skip_interval (n:=29) (w:=0x40c808061015808fe04048080a08058080604788086a40018080e04098081208) (by decide +kernel))
private theorem s120277x0_1 : Sum (candidate 120277) 1 119 39 := checked (by decide +kernel)
private theorem p120277x0_1 : Sum (page 120277) 0 32 7649 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120277x1_2 : Sum (page 120277) 32 32 (-6159) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120277x2_3 : Sum (page 120277) 64 4 9420 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120277x1_3 : Sum (page 120277) 32 36 3261 := join (a:=32) (n:=32) (m:=4) (z:=(-6159)) (w:=9420) p120277x1_2 p120277x2_3
private theorem p120277x0_3 : Sum (page 120277) 0 68 10910 := join (a:=0) (n:=32) (m:=36) (z:=7649) (w:=3261) p120277x0_1 p120277x1_3
private theorem r120277 : Mixed 120277 120278 := rect_one (certify (K:=119) (blocks:=68) (s:=39) (t:=10910) (by decide +kernel) s120277x0_1 p120277x0_3 (by decide +kernel))
private theorem g120277 : Mixed 120278 120283 := from_sparse (skip_interval (n:=5) (w:=0x2038200602) (by decide +kernel))
private theorem s120283x0_1 : Sum (candidate 120283) 1 119 46 := checked (by decide +kernel)
private theorem p120283x0_1 : Sum (page 120283) 0 32 7645 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120283x1_2 : Sum (page 120283) 32 32 (-6161) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120283x2_3 : Sum (page 120283) 64 4 9419 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120283x1_3 : Sum (page 120283) 32 36 3258 := join (a:=32) (n:=32) (m:=4) (z:=(-6161)) (w:=9419) p120283x1_2 p120283x2_3
private theorem p120283x0_3 : Sum (page 120283) 0 68 10903 := join (a:=0) (n:=32) (m:=36) (z:=7645) (w:=3258) p120283x0_1 p120283x1_3
private theorem r120283 : Mixed 120283 120284 := rect_one (certify (K:=119) (blocks:=68) (s:=46) (t:=10903) (by decide +kernel) s120283x0_1 p120283x0_3 (by decide +kernel))
private theorem g120283 : Mixed 120284 120293 := from_sparse (skip_interval (n:=9) (w:=0x4018081a20128086e04) (by decide +kernel))
private theorem s120293x0_1 : Sum (candidate 120293) 1 119 45 := checked (by decide +kernel)
private theorem p120293x0_1 : Sum (page 120293) 0 32 7652 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120293x1_2 : Sum (page 120293) 32 32 (-6170) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120293x2_3 : Sum (page 120293) 64 4 9422 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120293x1_3 : Sum (page 120293) 32 36 3252 := join (a:=32) (n:=32) (m:=4) (z:=(-6170)) (w:=9422) p120293x1_2 p120293x2_3
private theorem p120293x0_3 : Sum (page 120293) 0 68 10904 := join (a:=0) (n:=32) (m:=36) (z:=7652) (w:=3252) p120293x0_1 p120293x1_3
private theorem r120293 : Mixed 120293 120294 := rect_one (certify (K:=119) (blocks:=68) (s:=45) (t:=10904) (by decide +kernel) s120293x0_1 p120293x0_3 (by decide +kernel))
private theorem g120293 : Mixed 120294 120299 := from_sparse (skip_interval (n:=5) (w:=0x2018200a02) (by decide +kernel))
private theorem s120299x0_1 : Sum (candidate 120299) 1 119 42 := checked (by decide +kernel)
private theorem p120299x0_1 : Sum (page 120299) 0 32 7661 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120299x1_2 : Sum (page 120299) 32 32 (-6176) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120299x2_3 : Sum (page 120299) 64 4 9422 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120299x1_3 : Sum (page 120299) 32 36 3246 := join (a:=32) (n:=32) (m:=4) (z:=(-6176)) (w:=9422) p120299x1_2 p120299x2_3
private theorem p120299x0_3 : Sum (page 120299) 0 68 10907 := join (a:=0) (n:=32) (m:=36) (z:=7661) (w:=3246) p120299x0_1 p120299x1_3
private theorem r120299 : Mixed 120299 120300 := rect_one (certify (K:=119) (blocks:=68) (s:=42) (t:=10907) (by decide +kernel) s120299x0_1 p120299x0_3 (by decide +kernel))
private theorem g120299 : Mixed 120300 120319 := from_sparse (skip_interval (n:=19) (w:=0x89e04018082e080f8080604058080a10048087604) (by decide +kernel))
private theorem s120319x0_1 : Sum (candidate 120319) 1 119 61 := checked (by decide +kernel)
private theorem p120319x0_1 : Sum (page 120319) 0 32 7613 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120319x1_2 : Sum (page 120319) 32 32 (-6140) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120319x2_3 : Sum (page 120319) 64 4 9415 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120319x1_3 : Sum (page 120319) 32 36 3275 := join (a:=32) (n:=32) (m:=4) (z:=(-6140)) (w:=9415) p120319x1_2 p120319x2_3
private theorem p120319x0_3 : Sum (page 120319) 0 68 10888 := join (a:=0) (n:=32) (m:=36) (z:=7613) (w:=3275) p120319x0_1 p120319x1_3
private theorem r120319 : Mixed 120319 120320 := rect_one (certify (K:=119) (blocks:=68) (s:=61) (t:=10888) (by decide +kernel) s120319x0_1 p120319x0_3 (by decide +kernel))
private theorem g120319 : Mixed 120320 120331 := from_sparse (skip_interval (n:=11) (w:=0x816080180832040380812eb) (by decide +kernel))
private theorem s120331x0_1 : Sum (candidate 120331) 1 119 66 := checked (by decide +kernel)
private theorem p120331x0_1 : Sum (page 120331) 0 32 7606 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120331x1_2 : Sum (page 120331) 32 32 (-6143) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120331x2_3 : Sum (page 120331) 64 4 9420 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120331x1_3 : Sum (page 120331) 32 36 3277 := join (a:=32) (n:=32) (m:=4) (z:=(-6143)) (w:=9420) p120331x1_2 p120331x2_3
private theorem p120331x0_3 : Sum (page 120331) 0 68 10883 := join (a:=0) (n:=32) (m:=36) (z:=7606) (w:=3277) p120331x0_1 p120331x1_3
private theorem r120331 : Mixed 120331 120332 := rect_one (certify (K:=119) (blocks:=68) (s:=66) (t:=10883) (by decide +kernel) s120331x0_1 p120331x0_3 (by decide +kernel))
private theorem g120331 : Mixed 120332 120349 := from_sparse (skip_interval (n:=17) (w:=0x44b8080608088081a040d8080e10028080604) (by decide +kernel))
private theorem s120349x0_1 : Sum (candidate 120349) 1 119 56 := checked (by decide +kernel)
private theorem p120349x0_1 : Sum (page 120349) 0 32 7621 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120349x1_2 : Sum (page 120349) 32 32 (-6154) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120349x2_3 : Sum (page 120349) 64 4 9426 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120349x1_3 : Sum (page 120349) 32 36 3272 := join (a:=32) (n:=32) (m:=4) (z:=(-6154)) (w:=9426) p120349x1_2 p120349x2_3
private theorem p120349x0_3 : Sum (page 120349) 0 68 10893 := join (a:=0) (n:=32) (m:=36) (z:=7621) (w:=3272) p120349x0_1 p120349x1_3
private theorem r120349 : Mixed 120349 120350 := rect_one (certify (K:=119) (blocks:=68) (s:=56) (t:=10893) (by decide +kernel) s120349x0_1 p120349x0_3 (by decide +kernel))
private theorem g120349 : Mixed 120350 120371 := from_sparse (skip_interval (n:=21) (w:=0x2018401a02028100602128202e02048100a021e8800602) (by decide +kernel))
private theorem s120371x0_1 : Sum (candidate 120371) 1 119 59 := checked (by decide +kernel)
private theorem p120371x0_1 : Sum (page 120371) 0 32 7622 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120371x1_2 : Sum (page 120371) 32 32 (-6165) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120371x2_3 : Sum (page 120371) 64 4 9433 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120371x1_3 : Sum (page 120371) 32 36 3268 := join (a:=32) (n:=32) (m:=4) (z:=(-6165)) (w:=9433) p120371x1_2 p120371x2_3
private theorem p120371x0_3 : Sum (page 120371) 0 68 10890 := join (a:=0) (n:=32) (m:=36) (z:=7622) (w:=3268) p120371x0_1 p120371x1_3
private theorem r120371 : Mixed 120371 120372 := rect_one (certify (K:=119) (blocks:=68) (s:=59) (t:=10890) (by decide +kernel) s120371x0_1 p120371x0_3 (by decide +kernel))
private theorem g120371 : Mixed 120372 120383 := from_sparse (skip_interval (n:=11) (w:=0x80604038082208048081604) (by decide +kernel))
private theorem s120383x0_1 : Sum (candidate 120383) 1 119 34 := checked (by decide +kernel)
private theorem p120383x0_1 : Sum (page 120383) 0 32 7662 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120383x1_2 : Sum (page 120383) 32 32 (-6168) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120383x2_3 : Sum (page 120383) 64 4 9421 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120383x1_3 : Sum (page 120383) 32 36 3253 := join (a:=32) (n:=32) (m:=4) (z:=(-6168)) (w:=9421) p120383x1_2 p120383x2_3
private theorem p120383x0_3 : Sum (page 120383) 0 68 10915 := join (a:=0) (n:=32) (m:=36) (z:=7662) (w:=3253) p120383x0_1 p120383x1_3
private theorem r120383 : Mixed 120383 120384 := rect_one (certify (K:=119) (blocks:=68) (s:=34) (t:=10915) (by decide +kernel) s120383x0_1 p120383x0_3 (by decide +kernel))
private theorem g120383 : Mixed 120384 120391 := from_sparse (skip_interval (n:=7) (w:=0x90604018080a40) (by decide +kernel))
private theorem s120391x0_1 : Sum (candidate 120391) 1 119 50 := checked (by decide +kernel)
private theorem p120391x0_1 : Sum (page 120391) 0 32 7652 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120391x1_2 : Sum (page 120391) 32 32 (-6176) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120391x2_3 : Sum (page 120391) 64 4 9423 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120391x1_3 : Sum (page 120391) 32 36 3247 := join (a:=32) (n:=32) (m:=4) (z:=(-6176)) (w:=9423) p120391x1_2 p120391x2_3
private theorem p120391x0_3 : Sum (page 120391) 0 68 10899 := join (a:=0) (n:=32) (m:=36) (z:=7652) (w:=3247) p120391x0_1 p120391x1_3
private theorem r120391 : Mixed 120391 120392 := rect_one (certify (K:=119) (blocks:=68) (s:=50) (t:=10899) (by decide +kernel) s120391x0_1 p120391x0_3 (by decide +kernel))
private theorem g120391 : Mixed 120392 120397 := from_sparse (skip_interval (n:=5) (w:=0x4028083608) (by decide +kernel))
private theorem s120397x0_1 : Sum (candidate 120397) 1 119 43 := checked (by decide +kernel)
private theorem p120397x0_1 : Sum (page 120397) 0 32 7647 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120397x1_2 : Sum (page 120397) 32 32 (-6160) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120397x2_3 : Sum (page 120397) 64 4 9419 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120397x1_3 : Sum (page 120397) 32 36 3259 := join (a:=32) (n:=32) (m:=4) (z:=(-6160)) (w:=9419) p120397x1_2 p120397x2_3
private theorem p120397x0_3 : Sum (page 120397) 0 68 10906 := join (a:=0) (n:=32) (m:=36) (z:=7647) (w:=3259) p120397x0_1 p120397x1_3
private theorem r120397 : Mixed 120397 120398 := rect_one (certify (K:=119) (blocks:=68) (s:=43) (t:=10906) (by decide +kernel) s120397x0_1 p120397x0_3 (by decide +kernel))
private theorem g120397 : Mixed 120398 120401 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s120401x0_1 : Sum (candidate 120401) 1 119 37 := checked (by decide +kernel)
private theorem p120401x0_1 : Sum (page 120401) 0 32 7657 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120401x1_2 : Sum (page 120401) 32 32 (-6169) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120401x2_3 : Sum (page 120401) 64 4 9424 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120401x1_3 : Sum (page 120401) 32 36 3255 := join (a:=32) (n:=32) (m:=4) (z:=(-6169)) (w:=9424) p120401x1_2 p120401x2_3
private theorem p120401x0_3 : Sum (page 120401) 0 68 10912 := join (a:=0) (n:=32) (m:=36) (z:=7657) (w:=3255) p120401x0_1 p120401x1_3
private theorem r120401 : Mixed 120401 120402 := rect_one (certify (K:=119) (blocks:=68) (s:=37) (t:=10912) (by decide +kernel) s120401x0_1 p120401x0_3 (by decide +kernel))
private theorem g120401 : Mixed 120402 120409 := from_sparse (skip_interval (n:=7) (w:=0x200e02018102602) (by decide +kernel))
private theorem s120409x0_1 : Sum (candidate 120409) 1 119 52 := checked (by decide +kernel)
private theorem p120409x0_1 : Sum (page 120409) 0 32 7651 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120409x1_2 : Sum (page 120409) 32 32 (-6175) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120409x2_3 : Sum (page 120409) 64 4 9421 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120409x1_3 : Sum (page 120409) 32 36 3246 := join (a:=32) (n:=32) (m:=4) (z:=(-6175)) (w:=9421) p120409x1_2 p120409x2_3
private theorem p120409x0_3 : Sum (page 120409) 0 68 10897 := join (a:=0) (n:=32) (m:=36) (z:=7651) (w:=3246) p120409x0_1 p120409x1_3
private theorem r120409 : Mixed 120409 120410 := rect_one (certify (K:=119) (blocks:=68) (s:=52) (t:=10897) (by decide +kernel) s120409x0_1 p120409x0_3 (by decide +kernel))
private theorem g120409 : Mixed 120410 120413 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s120413x0_1 : Sum (candidate 120413) 1 119 64 := checked (by decide +kernel)
private theorem p120413x0_1 : Sum (page 120413) 0 32 7634 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120413x1_2 : Sum (page 120413) 32 32 (-6164) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120413x2_3 : Sum (page 120413) 64 4 9415 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120413x1_3 : Sum (page 120413) 32 36 3251 := join (a:=32) (n:=32) (m:=4) (z:=(-6164)) (w:=9415) p120413x1_2 p120413x2_3
private theorem p120413x0_3 : Sum (page 120413) 0 68 10885 := join (a:=0) (n:=32) (m:=36) (z:=7634) (w:=3251) p120413x0_1 p120413x1_3
private theorem r120413 : Mixed 120413 120414 := rect_one (certify (K:=119) (blocks:=68) (s:=64) (t:=10885) (by decide +kernel) s120413x0_1 p120413x0_3 (by decide +kernel))
private theorem g120413 : Mixed 120414 120427 := from_sparse (skip_interval (n:=13) (w:=0x20c8200602038101a02018800a02) (by decide +kernel))
private theorem s120427x0_1 : Sum (candidate 120427) 1 119 47 := checked (by decide +kernel)
private theorem p120427x0_1 : Sum (page 120427) 0 32 7642 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120427x1_2 : Sum (page 120427) 32 32 (-6146) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120427x2_3 : Sum (page 120427) 64 4 9406 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120427x1_3 : Sum (page 120427) 32 36 3260 := join (a:=32) (n:=32) (m:=4) (z:=(-6146)) (w:=9406) p120427x1_2 p120427x2_3
private theorem p120427x0_3 : Sum (page 120427) 0 68 10902 := join (a:=0) (n:=32) (m:=36) (z:=7642) (w:=3260) p120427x0_1 p120427x1_3
private theorem r120427 : Mixed 120427 120428 := rect_one (certify (K:=119) (blocks:=68) (s:=47) (t:=10902) (by decide +kernel) s120427x0_1 p120427x0_3 (by decide +kernel))
private theorem g120427 : Mixed 120428 120431 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s120431x0_1 : Sum (candidate 120431) 1 119 40 := checked (by decide +kernel)
private theorem p120431x0_1 : Sum (page 120431) 0 32 7656 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120431x1_2 : Sum (page 120431) 32 32 (-6153) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120431x2_3 : Sum (page 120431) 64 4 9406 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120431x1_3 : Sum (page 120431) 32 36 3253 := join (a:=32) (n:=32) (m:=4) (z:=(-6153)) (w:=9406) p120431x1_2 p120431x2_3
private theorem p120431x0_3 : Sum (page 120431) 0 68 10909 := join (a:=0) (n:=32) (m:=36) (z:=7656) (w:=3253) p120431x0_1 p120431x1_3
private theorem r120431 : Mixed 120431 120432 := rect_one (certify (K:=119) (blocks:=68) (s:=40) (t:=10909) (by decide +kernel) s120431x0_1 p120431x0_3 (by decide +kernel))
private theorem g120431 : Mixed 120432 120473 := from_sparse (skip_interval (n:=41) (w:=0x8018086a045980812100380816040180946080280806040b8080e80288080a04158080608058083a0401808a610) (by decide +kernel))
private theorem s120473x0_1 : Sum (candidate 120473) 1 119 81 := checked (by decide +kernel)
private theorem p120473x0_1 : Sum (page 120473) 0 32 7640 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120473x1_2 : Sum (page 120473) 32 32 (-6176) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120473x2_3 : Sum (page 120473) 64 4 9404 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120473x1_3 : Sum (page 120473) 32 36 3228 := join (a:=32) (n:=32) (m:=4) (z:=(-6176)) (w:=9404) p120473x1_2 p120473x2_3
private theorem p120473x0_3 : Sum (page 120473) 0 68 10868 := join (a:=0) (n:=32) (m:=36) (z:=7640) (w:=3228) p120473x0_1 p120473x1_3
private theorem r120473 : Mixed 120473 120474 := rect_one (certify (K:=119) (blocks:=68) (s:=81) (t:=10868) (by decide +kernel) s120473x0_1 p120473x0_3 (by decide +kernel))
private theorem g120473 : Mixed 120474 120503 := from_sparse (skip_interval (n:=29) (w:=0x20d8105202548400602328106202018208e02028101202698802202018103202) (by decide +kernel))
private theorem s120503x0_1 : Sum (candidate 120503) 1 119 69 := checked (by decide +kernel)
private theorem p120503x0_1 : Sum (page 120503) 0 32 7623 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120503x1_2 : Sum (page 120503) 32 32 (-6150) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120503x2_3 : Sum (page 120503) 64 4 9407 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120503x1_3 : Sum (page 120503) 32 36 3257 := join (a:=32) (n:=32) (m:=4) (z:=(-6150)) (w:=9407) p120503x1_2 p120503x2_3
private theorem p120503x0_3 : Sum (page 120503) 0 68 10880 := join (a:=0) (n:=32) (m:=36) (z:=7623) (w:=3257) p120503x0_1 p120503x1_3
private theorem r120503 : Mixed 120503 120504 := rect_one (certify (K:=119) (blocks:=68) (s:=69) (t:=10880) (by decide +kernel) s120503x0_1 p120503x0_3 (by decide +kernel))
private theorem g120503 : Mixed 120504 120511 := from_sparse (skip_interval (n:=7) (w:=0x84a04018080a08) (by decide +kernel))
private theorem s120511x0_1 : Sum (candidate 120511) 1 119 83 := checked (by decide +kernel)
private theorem p120511x0_1 : Sum (page 120511) 0 32 7612 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120511x1_2 : Sum (page 120511) 32 32 (-6153) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120511x2_3 : Sum (page 120511) 64 4 9407 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120511x1_3 : Sum (page 120511) 32 36 3254 := join (a:=32) (n:=32) (m:=4) (z:=(-6153)) (w:=9407) p120511x1_2 p120511x2_3
private theorem p120511x0_3 : Sum (page 120511) 0 68 10866 := join (a:=0) (n:=32) (m:=36) (z:=7612) (w:=3254) p120511x0_1 p120511x1_3
private theorem r120511 : Mixed 120511 120512 := rect_one (certify (K:=119) (blocks:=68) (s:=83) (t:=10866) (by decide +kernel) s120511x0_1 p120511x0_3 (by decide +kernel))
private theorem g120511 : Mixed 120512 120539 := from_sparse (skip_interval (n:=27) (w:=0x81208028080e04018085610058080604068097e08048082604028080640) (by decide +kernel))
private theorem s120539x0_1 : Sum (candidate 120539) 1 119 72 := checked (by decide +kernel)
private theorem p120539x0_1 : Sum (page 120539) 0 32 7606 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120539x1_2 : Sum (page 120539) 32 32 (-6133) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120539x2_3 : Sum (page 120539) 64 4 9404 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120539x1_3 : Sum (page 120539) 32 36 3271 := join (a:=32) (n:=32) (m:=4) (z:=(-6133)) (w:=9404) p120539x1_2 p120539x2_3
private theorem p120539x0_3 : Sum (page 120539) 0 68 10877 := join (a:=0) (n:=32) (m:=36) (z:=7606) (w:=3271) p120539x0_1 p120539x1_3
private theorem r120539 : Mixed 120539 120540 := rect_one (certify (K:=119) (blocks:=68) (s:=72) (t:=10877) (by decide +kernel) s120539x0_1 p120539x0_3 (by decide +kernel))
private theorem g120539 : Mixed 120540 120551 := from_sparse (skip_interval (n:=11) (w:=0x80604038080a20018092a04) (by decide +kernel))
private theorem s120551x0_1 : Sum (candidate 120551) 1 119 79 := checked (by decide +kernel)
private theorem p120551x0_1 : Sum (page 120551) 0 32 7604 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120551x1_2 : Sum (page 120551) 32 32 (-6134) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120551x2_3 : Sum (page 120551) 64 4 9400 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120551x1_3 : Sum (page 120551) 32 36 3266 := join (a:=32) (n:=32) (m:=4) (z:=(-6134)) (w:=9400) p120551x1_2 p120551x2_3
private theorem p120551x0_3 : Sum (page 120551) 0 68 10870 := join (a:=0) (n:=32) (m:=36) (z:=7604) (w:=3266) p120551x0_1 p120551x1_3
private theorem r120551 : Mixed 120551 120552 := rect_one (certify (K:=119) (blocks:=68) (s:=79) (t:=10870) (by decide +kernel) s120551x0_1 p120551x0_3 (by decide +kernel))
private theorem g120551 : Mixed 120552 120557 := from_sparse (skip_interval (n:=5) (w:=0x40d8083a08) (by decide +kernel))
private theorem s120557x0_1 : Sum (candidate 120557) 1 119 91 := checked (by decide +kernel)
private theorem p120557x0_1 : Sum (page 120557) 0 32 7617 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120557x1_2 : Sum (page 120557) 32 32 (-6162) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120557x2_3 : Sum (page 120557) 64 4 9403 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120557x1_3 : Sum (page 120557) 32 36 3241 := join (a:=32) (n:=32) (m:=4) (z:=(-6162)) (w:=9403) p120557x1_2 p120557x2_3
private theorem p120557x0_3 : Sum (page 120557) 0 68 10858 := join (a:=0) (n:=32) (m:=36) (z:=7617) (w:=3241) p120557x0_1 p120557x1_3
private theorem r120557 : Mixed 120557 120558 := rect_one (certify (K:=119) (blocks:=68) (s:=91) (t:=10858) (by decide +kernel) s120557x0_1 p120557x0_3 (by decide +kernel))
private theorem g120557 : Mixed 120558 120563 := from_sparse (skip_interval (n:=5) (w:=0x2018403e02) (by decide +kernel))
private theorem s120563x0_1 : Sum (candidate 120563) 1 119 100 := checked (by decide +kernel)
private theorem p120563x0_1 : Sum (page 120563) 0 32 7617 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120563x1_2 : Sum (page 120563) 32 32 (-6165) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120563x2_3 : Sum (page 120563) 64 4 9397 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120563x1_3 : Sum (page 120563) 32 36 3232 := join (a:=32) (n:=32) (m:=4) (z:=(-6165)) (w:=9397) p120563x1_2 p120563x2_3
private theorem p120563x0_3 : Sum (page 120563) 0 68 10849 := join (a:=0) (n:=32) (m:=36) (z:=7617) (w:=3232) p120563x0_1 p120563x1_3
private theorem r120563 : Mixed 120563 120564 := rect_one (certify (K:=119) (blocks:=68) (s:=100) (t:=10849) (by decide +kernel) s120563x0_1 p120563x0_3 (by decide +kernel))
private theorem g120563 : Mixed 120564 120569 := from_sparse (skip_interval (n:=5) (w:=0x8018080a04) (by decide +kernel))
private theorem s120569x0_1 : Sum (candidate 120569) 1 119 100 := checked (by decide +kernel)
private theorem p120569x0_1 : Sum (page 120569) 0 32 7623 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120569x1_2 : Sum (page 120569) 32 32 (-6178) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120569x2_3 : Sum (page 120569) 64 4 9404 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120569x1_3 : Sum (page 120569) 32 36 3226 := join (a:=32) (n:=32) (m:=4) (z:=(-6178)) (w:=9404) p120569x1_2 p120569x2_3
private theorem p120569x0_3 : Sum (page 120569) 0 68 10849 := join (a:=0) (n:=32) (m:=36) (z:=7623) (w:=3226) p120569x0_1 p120569x1_3
private theorem r120569 : Mixed 120569 120570 := rect_one (certify (K:=119) (blocks:=68) (s:=100) (t:=10849) (by decide +kernel) s120569x0_1 p120569x0_3 (by decide +kernel))
private theorem g120569 : Mixed 120570 120577 := from_sparse (skip_interval (n:=7) (w:=0x4003202048101602) (by decide +kernel))
private theorem s120577x0_1 : Sum (candidate 120577) 1 119 96 := checked (by decide +kernel)
private theorem p120577x0_1 : Sum (page 120577) 0 32 7630 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120577x1_2 : Sum (page 120577) 32 32 (-6185) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120577x2_3 : Sum (page 120577) 64 4 9408 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120577x1_3 : Sum (page 120577) 32 36 3223 := join (a:=32) (n:=32) (m:=4) (z:=(-6185)) (w:=9408) p120577x1_2 p120577x2_3
private theorem p120577x0_3 : Sum (page 120577) 0 68 10853 := join (a:=0) (n:=32) (m:=36) (z:=7630) (w:=3223) p120577x0_1 p120577x1_3
private theorem r120577 : Mixed 120577 120578 := rect_one (certify (K:=119) (blocks:=68) (s:=96) (t:=10853) (by decide +kernel) s120577x0_1 p120577x0_3 (by decide +kernel))
private theorem g120577 : Mixed 120578 120587 := from_sparse (skip_interval (n:=9) (w:=0x2018204a02088100602) (by decide +kernel))
private theorem s120587x0_1 : Sum (candidate 120587) 1 119 65 := checked (by decide +kernel)
private theorem p120587x0_1 : Sum (page 120587) 0 32 7641 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120587x1_2 : Sum (page 120587) 32 32 (-6167) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120587x2_3 : Sum (page 120587) 64 4 9410 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120587x1_3 : Sum (page 120587) 32 36 3243 := join (a:=32) (n:=32) (m:=4) (z:=(-6167)) (w:=9410) p120587x1_2 p120587x2_3
private theorem p120587x0_3 : Sum (page 120587) 0 68 10884 := join (a:=0) (n:=32) (m:=36) (z:=7641) (w:=3243) p120587x0_1 p120587x1_3
private theorem r120587 : Mixed 120587 120588 := rect_one (certify (K:=119) (blocks:=68) (s:=65) (t:=10884) (by decide +kernel) s120587x0_1 p120587x0_3 (by decide +kernel))
private theorem g120587 : Mixed 120588 120607 := from_sparse (skip_interval (n:=19) (w:=0x80a04018081a08298080604028081610048086204) (by decide +kernel))
private theorem s120607x0_1 : Sum (candidate 120607) 1 119 58 := checked (by decide +kernel)
private theorem p120607x0_1 : Sum (page 120607) 0 32 7620 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120607x1_2 : Sum (page 120607) 32 32 (-6149) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120607x2_3 : Sum (page 120607) 64 4 9420 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120607x1_3 : Sum (page 120607) 32 36 3271 := join (a:=32) (n:=32) (m:=4) (z:=(-6149)) (w:=9420) p120607x1_2 p120607x2_3
private theorem p120607x0_3 : Sum (page 120607) 0 68 10891 := join (a:=0) (n:=32) (m:=36) (z:=7620) (w:=3271) p120607x0_1 p120607x1_3
private theorem r120607 : Mixed 120607 120608 := rect_one (certify (K:=119) (blocks:=68) (s:=58) (t:=10891) (by decide +kernel) s120607x0_1 p120607x0_3 (by decide +kernel))
private theorem g120607 : Mixed 120608 120619 := from_sparse (skip_interval (n:=11) (w:=0x80e0801808ce040e808a220) (by decide +kernel))
private theorem s120619x0_1 : Sum (candidate 120619) 1 119 51 := checked (by decide +kernel)
private theorem p120619x0_1 : Sum (page 120619) 0 32 7616 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120619x1_2 : Sum (page 120619) 32 32 (-6133) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120619x2_3 : Sum (page 120619) 64 4 9415 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120619x1_3 : Sum (page 120619) 32 36 3282 := join (a:=32) (n:=32) (m:=4) (z:=(-6133)) (w:=9415) p120619x1_2 p120619x2_3
private theorem p120619x0_3 : Sum (page 120619) 0 68 10898 := join (a:=0) (n:=32) (m:=36) (z:=7616) (w:=3282) p120619x0_1 p120619x1_3
private theorem r120619 : Mixed 120619 120620 := rect_one (certify (K:=119) (blocks:=68) (s:=51) (t:=10898) (by decide +kernel) s120619x0_1 p120619x0_3 (by decide +kernel))
private theorem g120619 : Mixed 120620 120623 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s120623x0_1 : Sum (candidate 120623) 1 119 62 := checked (by decide +kernel)
private theorem p120623x0_1 : Sum (page 120623) 0 32 7595 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120623x1_2 : Sum (page 120623) 32 32 (-6122) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120623x2_3 : Sum (page 120623) 64 4 9414 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120623x1_3 : Sum (page 120623) 32 36 3292 := join (a:=32) (n:=32) (m:=4) (z:=(-6122)) (w:=9414) p120623x1_2 p120623x2_3
private theorem p120623x0_3 : Sum (page 120623) 0 68 10887 := join (a:=0) (n:=32) (m:=36) (z:=7595) (w:=3292) p120623x0_1 p120623x1_3
private theorem r120623 : Mixed 120623 120624 := rect_one (certify (K:=119) (blocks:=68) (s:=62) (t:=10887) (by decide +kernel) s120623x0_1 p120623x0_3 (by decide +kernel))
private theorem g120623 : Mixed 120624 120641 := from_sparse (skip_interval (n:=17) (w:=0x4001808f204028080608038088e04048098210) (by decide +kernel))
private theorem s120641x0_1 : Sum (candidate 120641) 1 119 44 := checked (by decide +kernel)
private theorem p120641x0_1 : Sum (page 120641) 0 32 7609 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120641x1_2 : Sum (page 120641) 32 32 (-6116) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120641x2_3 : Sum (page 120641) 64 4 9412 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120641x1_3 : Sum (page 120641) 32 36 3296 := join (a:=32) (n:=32) (m:=4) (z:=(-6116)) (w:=9412) p120641x1_2 p120641x2_3
private theorem p120641x0_3 : Sum (page 120641) 0 68 10905 := join (a:=0) (n:=32) (m:=36) (z:=7609) (w:=3296) p120641x0_1 p120641x1_3
private theorem r120641 : Mixed 120641 120642 := rect_one (certify (K:=119) (blocks:=68) (s:=44) (t:=10905) (by decide +kernel) s120641x0_1 p120641x0_3 (by decide +kernel))
private theorem g120641 : Mixed 120642 120647 := from_sparse (skip_interval (n:=5) (w:=0x204811be02) (by decide +kernel))
private theorem s120647x0_1 : Sum (candidate 120647) 1 119 17 := checked (by decide +kernel)
private theorem p120647x0_1 : Sum (page 120647) 0 32 7607 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120647x1_2 : Sum (page 120647) 32 32 (-6084) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120647x2_3 : Sum (page 120647) 64 4 9409 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120647x1_3 : Sum (page 120647) 32 36 3325 := join (a:=32) (n:=32) (m:=4) (z:=(-6084)) (w:=9409) p120647x1_2 p120647x2_3
private theorem p120647x0_3 : Sum (page 120647) 0 68 10932 := join (a:=0) (n:=32) (m:=36) (z:=7607) (w:=3325) p120647x0_1 p120647x1_3
private theorem r120647 : Mixed 120647 120648 := rect_one (certify (K:=119) (blocks:=68) (s:=17) (t:=10932) (by decide +kernel) s120647x0_1 p120647x0_3 (by decide +kernel))
private theorem g120647 : Mixed 120648 120661 := from_sparse (skip_interval (n:=13) (w:=0x4038080610028081a04018082208) (by decide +kernel))
private theorem s120661x0_1 : Sum (candidate 120661) 1 119 (-3) := checked (by decide +kernel)
private theorem p120661x0_1 : Sum (page 120661) 0 32 7628 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120661x1_2 : Sum (page 120661) 32 32 (-6087) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120661x2_3 : Sum (page 120661) 64 4 9411 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120661x1_3 : Sum (page 120661) 32 36 3324 := join (a:=32) (n:=32) (m:=4) (z:=(-6087)) (w:=9411) p120661x1_2 p120661x2_3
private theorem p120661x0_3 : Sum (page 120661) 0 68 10952 := join (a:=0) (n:=32) (m:=36) (z:=7628) (w:=3324) p120661x0_1 p120661x1_3
private theorem r120661 : Mixed 120661 120662 := rect_one (certify (K:=119) (blocks:=68) (s:=(-3)) (t:=10952) (by decide +kernel) s120661x0_1 p120661x0_3 (by decide +kernel))
private theorem g120661 : Mixed 120662 120671 := from_sparse (skip_interval (n:=9) (w:=0x2018108602028203602) (by decide +kernel))
private theorem s120671x0_1 : Sum (candidate 120671) 1 119 (-40) := checked (by decide +kernel)
private theorem p120671x0_1 : Sum (page 120671) 0 32 7647 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120671x1_2 : Sum (page 120671) 32 32 (-6074) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120671x2_3 : Sum (page 120671) 64 4 9416 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120671x1_3 : Sum (page 120671) 32 36 3342 := join (a:=32) (n:=32) (m:=4) (z:=(-6074)) (w:=9416) p120671x1_2 p120671x2_3
private theorem p120671x0_3 : Sum (page 120671) 0 68 10989 := join (a:=0) (n:=32) (m:=36) (z:=7647) (w:=3342) p120671x0_1 p120671x1_3
private theorem r120671 : Mixed 120671 120672 := rect_one (certify (K:=119) (blocks:=68) (s:=(-40)) (t:=10989) (by decide +kernel) s120671x0_1 p120671x0_3 (by decide +kernel))
private theorem g120671 : Mixed 120672 120677 := from_sparse (skip_interval (n:=5) (w:=0x4018080e20) (by decide +kernel))
private theorem s120677x0_1 : Sum (candidate 120677) 1 119 (-47) := checked (by decide +kernel)
private theorem p120677x0_1 : Sum (page 120677) 0 32 7680 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120677x1_2 : Sum (page 120677) 32 32 (-6099) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120677x2_3 : Sum (page 120677) 64 4 9415 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120677x1_3 : Sum (page 120677) 32 36 3316 := join (a:=32) (n:=32) (m:=4) (z:=(-6099)) (w:=9415) p120677x1_2 p120677x2_3
private theorem p120677x0_3 : Sum (page 120677) 0 68 10996 := join (a:=0) (n:=32) (m:=36) (z:=7680) (w:=3316) p120677x0_1 p120677x1_3
private theorem r120677 : Mixed 120677 120678 := rect_one (certify (K:=119) (blocks:=68) (s:=(-47)) (t:=10996) (by decide +kernel) s120677x0_1 p120677x0_3 (by decide +kernel))
private theorem g120677 : Mixed 120678 120689 := from_sparse (skip_interval (n:=11) (w:=0x400602028102202048201a02) (by decide +kernel))
private theorem s120689x0_1 : Sum (candidate 120689) 1 118 (-147) := checked (by decide +kernel)
private theorem p120689x0_1 : Sum (page 120689) 0 32 7664 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120689x1_2 : Sum (page 120689) 32 32 (-6074) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120689x2_3 : Sum (page 120689) 64 4 9414 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120689x1_3 : Sum (page 120689) 32 36 3340 := join (a:=32) (n:=32) (m:=4) (z:=(-6074)) (w:=9414) p120689x1_2 p120689x2_3
private theorem p120689x0_3 : Sum (page 120689) 0 68 11004 := join (a:=0) (n:=32) (m:=36) (z:=7664) (w:=3340) p120689x0_1 p120689x1_3
private theorem r120689 : Mixed 120689 120690 := rect_one (certify (K:=118) (blocks:=68) (s:=(-147)) (t:=11004) (by decide +kernel) s120689x0_1 p120689x0_3 (by decide +kernel))
private theorem g120689 : Mixed 120690 120691 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s120691x0_1 : Sum (candidate 120691) 1 118 (-155) := checked (by decide +kernel)
private theorem p120691x0_1 : Sum (page 120691) 0 32 7677 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120691x1_2 : Sum (page 120691) 32 32 (-6078) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120691x2_3 : Sum (page 120691) 64 4 9413 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p120691x1_3 : Sum (page 120691) 32 36 3335 := join (a:=32) (n:=32) (m:=4) (z:=(-6078)) (w:=9413) p120691x1_2 p120691x2_3
private theorem p120691x0_3 : Sum (page 120691) 0 68 11012 := join (a:=0) (n:=32) (m:=36) (z:=7677) (w:=3335) p120691x0_1 p120691x1_3
private theorem r120691 : Mixed 120691 120692 := rect_one (certify (K:=118) (blocks:=68) (s:=(-155)) (t:=11012) (by decide +kernel) s120691x0_1 p120691x0_3 (by decide +kernel))
private theorem g120691 : Mixed 120692 120709 := from_sparse (skip_interval (n:=17) (w:=0x4098080680058080e04048091208028080604) (by decide +kernel))
private theorem h0_1 : Mixed 120103 120104 := r120103
private theorem h1_2 : Mixed 120104 120121 := g120103
private theorem h2_3 : Mixed 120121 120122 := r120121
private theorem h1_3 : Mixed 120104 120122 := mixed_join (b:=120121) h1_2 h2_3
private theorem h0_3 : Mixed 120103 120122 := mixed_join (b:=120104) h0_1 h1_3
private theorem h3_4 : Mixed 120122 120157 := g120121
private theorem h4_5 : Mixed 120157 120158 := r120157
private theorem h5_6 : Mixed 120158 120163 := g120157
private theorem h4_6 : Mixed 120157 120163 := mixed_join (b:=120158) h4_5 h5_6
private theorem h3_6 : Mixed 120122 120163 := mixed_join (b:=120157) h3_4 h4_6
private theorem h0_6 : Mixed 120103 120163 := mixed_join (b:=120122) h0_3 h3_6
private theorem h6_7 : Mixed 120163 120164 := r120163
private theorem h7_8 : Mixed 120164 120167 := g120163
private theorem h8_9 : Mixed 120167 120168 := r120167
private theorem h7_9 : Mixed 120164 120168 := mixed_join (b:=120167) h7_8 h8_9
private theorem h6_9 : Mixed 120163 120168 := mixed_join (b:=120164) h6_7 h7_9
private theorem h9_10 : Mixed 120168 120181 := g120167
private theorem h10_11 : Mixed 120181 120182 := r120181
private theorem h11_12 : Mixed 120182 120193 := g120181
private theorem h10_12 : Mixed 120181 120193 := mixed_join (b:=120182) h10_11 h11_12
private theorem h9_12 : Mixed 120168 120193 := mixed_join (b:=120181) h9_10 h10_12
private theorem h6_12 : Mixed 120163 120193 := mixed_join (b:=120168) h6_9 h9_12
private theorem h0_12 : Mixed 120103 120193 := mixed_join (b:=120163) h0_6 h6_12
private theorem h12_13 : Mixed 120193 120194 := r120193
private theorem h13_14 : Mixed 120194 120199 := g120193
private theorem h14_15 : Mixed 120199 120200 := r120199
private theorem h13_15 : Mixed 120194 120200 := mixed_join (b:=120199) h13_14 h14_15
private theorem h12_15 : Mixed 120193 120200 := mixed_join (b:=120194) h12_13 h13_15
private theorem h15_16 : Mixed 120200 120209 := g120199
private theorem h16_17 : Mixed 120209 120210 := r120209
private theorem h17_18 : Mixed 120210 120223 := g120209
private theorem h16_18 : Mixed 120209 120223 := mixed_join (b:=120210) h16_17 h17_18
private theorem h15_18 : Mixed 120200 120223 := mixed_join (b:=120209) h15_16 h16_18
private theorem h12_18 : Mixed 120193 120223 := mixed_join (b:=120200) h12_15 h15_18
private theorem h18_19 : Mixed 120223 120224 := r120223
private theorem h19_20 : Mixed 120224 120233 := g120223
private theorem h20_21 : Mixed 120233 120234 := r120233
private theorem h19_21 : Mixed 120224 120234 := mixed_join (b:=120233) h19_20 h20_21
private theorem h18_21 : Mixed 120223 120234 := mixed_join (b:=120224) h18_19 h19_21
private theorem h21_22 : Mixed 120234 120247 := g120233
private theorem h22_23 : Mixed 120247 120248 := r120247
private theorem h23_24 : Mixed 120248 120277 := g120247
private theorem h22_24 : Mixed 120247 120277 := mixed_join (b:=120248) h22_23 h23_24
private theorem h21_24 : Mixed 120234 120277 := mixed_join (b:=120247) h21_22 h22_24
private theorem h18_24 : Mixed 120223 120277 := mixed_join (b:=120234) h18_21 h21_24
private theorem h12_24 : Mixed 120193 120277 := mixed_join (b:=120223) h12_18 h18_24
private theorem h0_24 : Mixed 120103 120277 := mixed_join (b:=120193) h0_12 h12_24
private theorem h24_25 : Mixed 120277 120278 := r120277
private theorem h25_26 : Mixed 120278 120283 := g120277
private theorem h26_27 : Mixed 120283 120284 := r120283
private theorem h25_27 : Mixed 120278 120284 := mixed_join (b:=120283) h25_26 h26_27
private theorem h24_27 : Mixed 120277 120284 := mixed_join (b:=120278) h24_25 h25_27
private theorem h27_28 : Mixed 120284 120293 := g120283
private theorem h28_29 : Mixed 120293 120294 := r120293
private theorem h29_30 : Mixed 120294 120299 := g120293
private theorem h28_30 : Mixed 120293 120299 := mixed_join (b:=120294) h28_29 h29_30
private theorem h27_30 : Mixed 120284 120299 := mixed_join (b:=120293) h27_28 h28_30
private theorem h24_30 : Mixed 120277 120299 := mixed_join (b:=120284) h24_27 h27_30
private theorem h30_31 : Mixed 120299 120300 := r120299
private theorem h31_32 : Mixed 120300 120319 := g120299
private theorem h32_33 : Mixed 120319 120320 := r120319
private theorem h31_33 : Mixed 120300 120320 := mixed_join (b:=120319) h31_32 h32_33
private theorem h30_33 : Mixed 120299 120320 := mixed_join (b:=120300) h30_31 h31_33
private theorem h33_34 : Mixed 120320 120331 := g120319
private theorem h34_35 : Mixed 120331 120332 := r120331
private theorem h35_36 : Mixed 120332 120349 := g120331
private theorem h34_36 : Mixed 120331 120349 := mixed_join (b:=120332) h34_35 h35_36
private theorem h33_36 : Mixed 120320 120349 := mixed_join (b:=120331) h33_34 h34_36
private theorem h30_36 : Mixed 120299 120349 := mixed_join (b:=120320) h30_33 h33_36
private theorem h24_36 : Mixed 120277 120349 := mixed_join (b:=120299) h24_30 h30_36
private theorem h36_37 : Mixed 120349 120350 := r120349
private theorem h37_38 : Mixed 120350 120371 := g120349
private theorem h38_39 : Mixed 120371 120372 := r120371
private theorem h37_39 : Mixed 120350 120372 := mixed_join (b:=120371) h37_38 h38_39
private theorem h36_39 : Mixed 120349 120372 := mixed_join (b:=120350) h36_37 h37_39
private theorem h39_40 : Mixed 120372 120383 := g120371
private theorem h40_41 : Mixed 120383 120384 := r120383
private theorem h41_42 : Mixed 120384 120391 := g120383
private theorem h40_42 : Mixed 120383 120391 := mixed_join (b:=120384) h40_41 h41_42
private theorem h39_42 : Mixed 120372 120391 := mixed_join (b:=120383) h39_40 h40_42
private theorem h36_42 : Mixed 120349 120391 := mixed_join (b:=120372) h36_39 h39_42
private theorem h42_43 : Mixed 120391 120392 := r120391
private theorem h43_44 : Mixed 120392 120397 := g120391
private theorem h44_45 : Mixed 120397 120398 := r120397
private theorem h43_45 : Mixed 120392 120398 := mixed_join (b:=120397) h43_44 h44_45
private theorem h42_45 : Mixed 120391 120398 := mixed_join (b:=120392) h42_43 h43_45
private theorem h45_46 : Mixed 120398 120401 := g120397
private theorem h46_47 : Mixed 120401 120402 := r120401
private theorem h47_48 : Mixed 120402 120409 := g120401
private theorem h46_48 : Mixed 120401 120409 := mixed_join (b:=120402) h46_47 h47_48
private theorem h45_48 : Mixed 120398 120409 := mixed_join (b:=120401) h45_46 h46_48
private theorem h42_48 : Mixed 120391 120409 := mixed_join (b:=120398) h42_45 h45_48
private theorem h36_48 : Mixed 120349 120409 := mixed_join (b:=120391) h36_42 h42_48
private theorem h24_48 : Mixed 120277 120409 := mixed_join (b:=120349) h24_36 h36_48
private theorem h0_48 : Mixed 120103 120409 := mixed_join (b:=120277) h0_24 h24_48
private theorem h48_49 : Mixed 120409 120410 := r120409
private theorem h49_50 : Mixed 120410 120413 := g120409
private theorem h50_51 : Mixed 120413 120414 := r120413
private theorem h49_51 : Mixed 120410 120414 := mixed_join (b:=120413) h49_50 h50_51
private theorem h48_51 : Mixed 120409 120414 := mixed_join (b:=120410) h48_49 h49_51
private theorem h51_52 : Mixed 120414 120427 := g120413
private theorem h52_53 : Mixed 120427 120428 := r120427
private theorem h53_54 : Mixed 120428 120431 := g120427
private theorem h52_54 : Mixed 120427 120431 := mixed_join (b:=120428) h52_53 h53_54
private theorem h51_54 : Mixed 120414 120431 := mixed_join (b:=120427) h51_52 h52_54
private theorem h48_54 : Mixed 120409 120431 := mixed_join (b:=120414) h48_51 h51_54
private theorem h54_55 : Mixed 120431 120432 := r120431
private theorem h55_56 : Mixed 120432 120473 := g120431
private theorem h56_57 : Mixed 120473 120474 := r120473
private theorem h55_57 : Mixed 120432 120474 := mixed_join (b:=120473) h55_56 h56_57
private theorem h54_57 : Mixed 120431 120474 := mixed_join (b:=120432) h54_55 h55_57
private theorem h57_58 : Mixed 120474 120503 := g120473
private theorem h58_59 : Mixed 120503 120504 := r120503
private theorem h59_60 : Mixed 120504 120511 := g120503
private theorem h58_60 : Mixed 120503 120511 := mixed_join (b:=120504) h58_59 h59_60
private theorem h57_60 : Mixed 120474 120511 := mixed_join (b:=120503) h57_58 h58_60
private theorem h54_60 : Mixed 120431 120511 := mixed_join (b:=120474) h54_57 h57_60
private theorem h48_60 : Mixed 120409 120511 := mixed_join (b:=120431) h48_54 h54_60
private theorem h60_61 : Mixed 120511 120512 := r120511
private theorem h61_62 : Mixed 120512 120539 := g120511
private theorem h62_63 : Mixed 120539 120540 := r120539
private theorem h61_63 : Mixed 120512 120540 := mixed_join (b:=120539) h61_62 h62_63
private theorem h60_63 : Mixed 120511 120540 := mixed_join (b:=120512) h60_61 h61_63
private theorem h63_64 : Mixed 120540 120551 := g120539
private theorem h64_65 : Mixed 120551 120552 := r120551
private theorem h65_66 : Mixed 120552 120557 := g120551
private theorem h64_66 : Mixed 120551 120557 := mixed_join (b:=120552) h64_65 h65_66
private theorem h63_66 : Mixed 120540 120557 := mixed_join (b:=120551) h63_64 h64_66
private theorem h60_66 : Mixed 120511 120557 := mixed_join (b:=120540) h60_63 h63_66
private theorem h66_67 : Mixed 120557 120558 := r120557
private theorem h67_68 : Mixed 120558 120563 := g120557
private theorem h68_69 : Mixed 120563 120564 := r120563
private theorem h67_69 : Mixed 120558 120564 := mixed_join (b:=120563) h67_68 h68_69
private theorem h66_69 : Mixed 120557 120564 := mixed_join (b:=120558) h66_67 h67_69
private theorem h69_70 : Mixed 120564 120569 := g120563
private theorem h70_71 : Mixed 120569 120570 := r120569
private theorem h71_72 : Mixed 120570 120577 := g120569
private theorem h70_72 : Mixed 120569 120577 := mixed_join (b:=120570) h70_71 h71_72
private theorem h69_72 : Mixed 120564 120577 := mixed_join (b:=120569) h69_70 h70_72
private theorem h66_72 : Mixed 120557 120577 := mixed_join (b:=120564) h66_69 h69_72
private theorem h60_72 : Mixed 120511 120577 := mixed_join (b:=120557) h60_66 h66_72
private theorem h48_72 : Mixed 120409 120577 := mixed_join (b:=120511) h48_60 h60_72
private theorem h72_73 : Mixed 120577 120578 := r120577
private theorem h73_74 : Mixed 120578 120587 := g120577
private theorem h74_75 : Mixed 120587 120588 := r120587
private theorem h73_75 : Mixed 120578 120588 := mixed_join (b:=120587) h73_74 h74_75
private theorem h72_75 : Mixed 120577 120588 := mixed_join (b:=120578) h72_73 h73_75
private theorem h75_76 : Mixed 120588 120607 := g120587
private theorem h76_77 : Mixed 120607 120608 := r120607
private theorem h77_78 : Mixed 120608 120619 := g120607
private theorem h76_78 : Mixed 120607 120619 := mixed_join (b:=120608) h76_77 h77_78
private theorem h75_78 : Mixed 120588 120619 := mixed_join (b:=120607) h75_76 h76_78
private theorem h72_78 : Mixed 120577 120619 := mixed_join (b:=120588) h72_75 h75_78
private theorem h78_79 : Mixed 120619 120620 := r120619
private theorem h79_80 : Mixed 120620 120623 := g120619
private theorem h80_81 : Mixed 120623 120624 := r120623
private theorem h79_81 : Mixed 120620 120624 := mixed_join (b:=120623) h79_80 h80_81
private theorem h78_81 : Mixed 120619 120624 := mixed_join (b:=120620) h78_79 h79_81
private theorem h81_82 : Mixed 120624 120641 := g120623
private theorem h82_83 : Mixed 120641 120642 := r120641
private theorem h83_84 : Mixed 120642 120647 := g120641
private theorem h82_84 : Mixed 120641 120647 := mixed_join (b:=120642) h82_83 h83_84
private theorem h81_84 : Mixed 120624 120647 := mixed_join (b:=120641) h81_82 h82_84
private theorem h78_84 : Mixed 120619 120647 := mixed_join (b:=120624) h78_81 h81_84
private theorem h72_84 : Mixed 120577 120647 := mixed_join (b:=120619) h72_78 h78_84
private theorem h84_85 : Mixed 120647 120648 := r120647
private theorem h85_86 : Mixed 120648 120661 := g120647
private theorem h86_87 : Mixed 120661 120662 := r120661
private theorem h85_87 : Mixed 120648 120662 := mixed_join (b:=120661) h85_86 h86_87
private theorem h84_87 : Mixed 120647 120662 := mixed_join (b:=120648) h84_85 h85_87
private theorem h87_88 : Mixed 120662 120671 := g120661
private theorem h88_89 : Mixed 120671 120672 := r120671
private theorem h89_90 : Mixed 120672 120677 := g120671
private theorem h88_90 : Mixed 120671 120677 := mixed_join (b:=120672) h88_89 h89_90
private theorem h87_90 : Mixed 120662 120677 := mixed_join (b:=120671) h87_88 h88_90
private theorem h84_90 : Mixed 120647 120677 := mixed_join (b:=120662) h84_87 h87_90
private theorem h90_91 : Mixed 120677 120678 := r120677
private theorem h91_92 : Mixed 120678 120689 := g120677
private theorem h92_93 : Mixed 120689 120690 := r120689
private theorem h91_93 : Mixed 120678 120690 := mixed_join (b:=120689) h91_92 h92_93
private theorem h90_93 : Mixed 120677 120690 := mixed_join (b:=120678) h90_91 h91_93
private theorem h93_94 : Mixed 120690 120691 := g120689
private theorem h94_95 : Mixed 120691 120692 := r120691
private theorem h95_96 : Mixed 120692 120709 := g120691
private theorem h94_96 : Mixed 120691 120709 := mixed_join (b:=120692) h94_95 h95_96
private theorem h93_96 : Mixed 120690 120709 := mixed_join (b:=120691) h93_94 h94_96
private theorem h90_96 : Mixed 120677 120709 := mixed_join (b:=120690) h90_93 h93_96
private theorem h84_96 : Mixed 120647 120709 := mixed_join (b:=120677) h84_90 h90_96
private theorem h72_96 : Mixed 120577 120709 := mixed_join (b:=120647) h72_84 h84_96
private theorem h48_96 : Mixed 120409 120709 := mixed_join (b:=120577) h48_72 h72_96
private theorem h0_96 : Mixed 120103 120709 := mixed_join (b:=120409) h0_48 h48_96
public theorem rows : Mixed 120103 120709 := h0_96
end ButheNumeric.Rect.RectGroup238
