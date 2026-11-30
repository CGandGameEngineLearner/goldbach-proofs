module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup213
private theorem s106123x0_1 : Sum (candidate 106123) 1 127 (-370) := checked (by decide +kernel)
private theorem p106123x0_1 : Sum (page 106123) 0 32 8687 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106123x1_2 : Sum (page 106123) 32 32 (-6920) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106123x2_3 : Sum (page 106123) 64 8 3176 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106123x1_3 : Sum (page 106123) 32 40 (-3744) := join (a:=32) (n:=32) (m:=8) (z:=(-6920)) (w:=3176) p106123x1_2 p106123x2_3
private theorem p106123x0_3 : Sum (page 106123) 0 72 4943 := join (a:=0) (n:=32) (m:=40) (z:=8687) (w:=(-3744)) p106123x0_1 p106123x1_3
private theorem r106123 : Mixed 106123 106124 := rect_one (certify (K:=127) (blocks:=72) (s:=(-370)) (t:=4943) (by decide +kernel) s106123x0_1 p106123x0_3 (by decide +kernel))
private theorem g106123 : Mixed 106124 106129 := from_sparse (skip_interval (n:=5) (w:=0x10038080604) (by decide +kernel))
private theorem s106129x0_1 : Sum (candidate 106129) 1 127 (-385) := checked (by decide +kernel)
private theorem p106129x0_1 : Sum (page 106129) 0 32 8682 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106129x1_2 : Sum (page 106129) 32 32 (-6907) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106129x2_3 : Sum (page 106129) 64 8 3183 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106129x1_3 : Sum (page 106129) 32 40 (-3724) := join (a:=32) (n:=32) (m:=8) (z:=(-6907)) (w:=3183) p106129x1_2 p106129x2_3
private theorem p106129x0_3 : Sum (page 106129) 0 72 4958 := join (a:=0) (n:=32) (m:=40) (z:=8682) (w:=(-3724)) p106129x0_1 p106129x1_3
private theorem r106129 : Mixed 106129 106130 := rect_one (certify (K:=127) (blocks:=72) (s:=(-385)) (t:=4958) (by decide +kernel) s106129x0_1 p106129x0_3 (by decide +kernel))
private theorem g106129 : Mixed 106130 106163 := from_sparse (skip_interval (n:=33) (w:=0x2018406a0229810120209820ca020181166020288006020381016020d8200a02698100602) (by decide +kernel))
private theorem s106163x0_1 : Sum (candidate 106163) 1 127 (-372) := checked (by decide +kernel)
private theorem p106163x0_1 : Sum (page 106163) 0 32 8683 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106163x1_2 : Sum (page 106163) 32 32 (-6935) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106163x2_3 : Sum (page 106163) 64 8 3197 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106163x1_3 : Sum (page 106163) 32 40 (-3738) := join (a:=32) (n:=32) (m:=8) (z:=(-6935)) (w:=3197) p106163x1_2 p106163x2_3
private theorem p106163x0_3 : Sum (page 106163) 0 72 4945 := join (a:=0) (n:=32) (m:=40) (z:=8683) (w:=(-3738)) p106163x0_1 p106163x1_3
private theorem r106163 : Mixed 106163 106164 := rect_one (certify (K:=127) (blocks:=72) (s:=(-372)) (t:=4945) (by decide +kernel) s106163x0_1 p106163x0_3 (by decide +kernel))
private theorem g106163 : Mixed 106164 106181 := from_sparse (skip_interval (n:=17) (w:=0x401808b2400c8081204068080e08018080a04) (by decide +kernel))
private theorem s106181x0_1 : Sum (candidate 106181) 1 127 (-319) := checked (by decide +kernel)
private theorem p106181x0_1 : Sum (page 106181) 0 32 8700 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106181x1_2 : Sum (page 106181) 32 32 (-7005) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106181x2_3 : Sum (page 106181) 64 8 3197 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106181x1_3 : Sum (page 106181) 32 40 (-3808) := join (a:=32) (n:=32) (m:=8) (z:=(-7005)) (w:=3197) p106181x1_2 p106181x2_3
private theorem p106181x0_3 : Sum (page 106181) 0 72 4892 := join (a:=0) (n:=32) (m:=40) (z:=8700) (w:=(-3808)) p106181x0_1 p106181x1_3
private theorem r106181 : Mixed 106181 106182 := rect_one (certify (K:=127) (blocks:=72) (s:=(-319)) (t:=4892) (by decide +kernel) s106181x0_1 p106181x0_3 (by decide +kernel))
private theorem g106181 : Mixed 106182 106187 := from_sparse (skip_interval (n:=5) (w:=0x2018206202) (by decide +kernel))
private theorem s106187x0_1 : Sum (candidate 106187) 1 127 (-314) := checked (by decide +kernel)
private theorem p106187x0_1 : Sum (page 106187) 0 32 8694 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106187x1_2 : Sum (page 106187) 32 32 (-7008) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106187x2_3 : Sum (page 106187) 64 8 3201 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106187x1_3 : Sum (page 106187) 32 40 (-3807) := join (a:=32) (n:=32) (m:=8) (z:=(-7008)) (w:=3201) p106187x1_2 p106187x2_3
private theorem p106187x0_3 : Sum (page 106187) 0 72 4887 := join (a:=0) (n:=32) (m:=40) (z:=8694) (w:=(-3807)) p106187x0_1 p106187x1_3
private theorem r106187 : Mixed 106187 106188 := rect_one (certify (K:=127) (blocks:=72) (s:=(-314)) (t:=4887) (by decide +kernel) s106187x0_1 p106187x0_3 (by decide +kernel))
private theorem g106187 : Mixed 106188 106189 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s106189x0_1 : Sum (candidate 106189) 1 127 (-321) := checked (by decide +kernel)
private theorem p106189x0_1 : Sum (page 106189) 0 32 8701 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106189x1_2 : Sum (page 106189) 32 32 (-7013) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106189x2_3 : Sum (page 106189) 64 8 3206 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106189x1_3 : Sum (page 106189) 32 40 (-3807) := join (a:=32) (n:=32) (m:=8) (z:=(-7013)) (w:=3206) p106189x1_2 p106189x2_3
private theorem p106189x0_3 : Sum (page 106189) 0 72 4894 := join (a:=0) (n:=32) (m:=40) (z:=8701) (w:=(-3807)) p106189x0_1 p106189x1_3
private theorem r106189 : Mixed 106189 106190 := rect_one (certify (K:=127) (blocks:=72) (s:=(-321)) (t:=4894) (by decide +kernel) s106189x0_1 p106189x0_3 (by decide +kernel))
private theorem g106189 : Mixed 106190 106207 := from_sparse (skip_interval (n:=17) (w:=0x20281006021e8202202018100a0233841e602) (by decide +kernel))
private theorem s106207x0_1 : Sum (candidate 106207) 1 127 (-314) := checked (by decide +kernel)
private theorem p106207x0_1 : Sum (page 106207) 0 32 8663 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106207x1_2 : Sum (page 106207) 32 32 (-6994) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106207x2_3 : Sum (page 106207) 64 8 3218 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106207x1_3 : Sum (page 106207) 32 40 (-3776) := join (a:=32) (n:=32) (m:=8) (z:=(-6994)) (w:=3218) p106207x1_2 p106207x2_3
private theorem p106207x0_3 : Sum (page 106207) 0 72 4887 := join (a:=0) (n:=32) (m:=40) (z:=8663) (w:=(-3776)) p106207x0_1 p106207x1_3
private theorem r106207 : Mixed 106207 106208 := rect_one (certify (K:=127) (blocks:=72) (s:=(-314)) (t:=4887) (by decide +kernel) s106207x0_1 p106207x0_3 (by decide +kernel))
private theorem g106207 : Mixed 106208 106213 := from_sparse (skip_interval (n:=5) (w:=0x4038081220) (by decide +kernel))
private theorem s106213x0_1 : Sum (candidate 106213) 1 127 (-337) := checked (by decide +kernel)
private theorem p106213x0_1 : Sum (page 106213) 0 32 8665 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106213x1_2 : Sum (page 106213) 32 32 (-6971) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106213x2_3 : Sum (page 106213) 64 8 3216 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106213x1_3 : Sum (page 106213) 32 40 (-3755) := join (a:=32) (n:=32) (m:=8) (z:=(-6971)) (w:=3216) p106213x1_2 p106213x2_3
private theorem p106213x0_3 : Sum (page 106213) 0 72 4910 := join (a:=0) (n:=32) (m:=40) (z:=8665) (w:=(-3755)) p106213x0_1 p106213x1_3
private theorem r106213 : Mixed 106213 106214 := rect_one (certify (K:=127) (blocks:=72) (s:=(-337)) (t:=4910) (by decide +kernel) s106213x0_1 p106213x0_3 (by decide +kernel))
private theorem g106213 : Mixed 106214 106217 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s106217x0_1 : Sum (candidate 106217) 1 127 (-335) := checked (by decide +kernel)
private theorem p106217x0_1 : Sum (page 106217) 0 32 8668 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106217x1_2 : Sum (page 106217) 32 32 (-6977) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106217x2_3 : Sum (page 106217) 64 8 3217 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106217x1_3 : Sum (page 106217) 32 40 (-3760) := join (a:=32) (n:=32) (m:=8) (z:=(-6977)) (w:=3217) p106217x1_2 p106217x2_3
private theorem p106217x0_3 : Sum (page 106217) 0 72 4908 := join (a:=0) (n:=32) (m:=40) (z:=8668) (w:=(-3760)) p106217x0_1 p106217x1_3
private theorem r106217 : Mixed 106217 106218 := rect_one (certify (K:=127) (blocks:=72) (s:=(-335)) (t:=4908) (by decide +kernel) s106217x0_1 p106217x0_3 (by decide +kernel))
private theorem g106217 : Mixed 106218 106219 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s106219x0_1 : Sum (candidate 106219) 1 127 (-330) := checked (by decide +kernel)
private theorem p106219x0_1 : Sum (page 106219) 0 32 8664 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106219x1_2 : Sum (page 106219) 32 32 (-6974) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106219x2_3 : Sum (page 106219) 64 8 3213 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106219x1_3 : Sum (page 106219) 32 40 (-3761) := join (a:=32) (n:=32) (m:=8) (z:=(-6974)) (w:=3213) p106219x1_2 p106219x2_3
private theorem p106219x0_3 : Sum (page 106219) 0 72 4903 := join (a:=0) (n:=32) (m:=40) (z:=8664) (w:=(-3761)) p106219x0_1 p106219x1_3
private theorem r106219 : Mixed 106219 106220 := rect_one (certify (K:=127) (blocks:=72) (s:=(-330)) (t:=4903) (by decide +kernel) s106219x0_1 p106219x0_3 (by decide +kernel))
private theorem g106219 : Mixed 106220 106243 := from_sparse (skip_interval (n:=23) (w:=0x90700018082e04028080608148082604048083210068080604) (by decide +kernel))
private theorem s106243x0_1 : Sum (candidate 106243) 1 127 (-305) := checked (by decide +kernel)
private theorem p106243x0_1 : Sum (page 106243) 0 32 8641 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106243x1_2 : Sum (page 106243) 32 32 (-6964) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106243x2_3 : Sum (page 106243) 64 8 3201 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106243x1_3 : Sum (page 106243) 32 40 (-3763) := join (a:=32) (n:=32) (m:=8) (z:=(-6964)) (w:=3201) p106243x1_2 p106243x2_3
private theorem p106243x0_3 : Sum (page 106243) 0 72 4878 := join (a:=0) (n:=32) (m:=40) (z:=8641) (w:=(-3763)) p106243x0_1 p106243x1_3
private theorem r106243 : Mixed 106243 106244 := rect_one (certify (K:=127) (blocks:=72) (s:=(-305)) (t:=4878) (by decide +kernel) s106243x0_1 p106243x0_3 (by decide +kernel))
private theorem g106243 : Mixed 106244 106261 := from_sparse (skip_interval (n:=17) (w:=0x41d8080610028080e040180816085a8083604) (by decide +kernel))
private theorem s106261x0_1 : Sum (candidate 106261) 1 127 (-294) := checked (by decide +kernel)
private theorem p106261x0_1 : Sum (page 106261) 0 32 8607 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106261x1_2 : Sum (page 106261) 32 32 (-6951) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106261x2_3 : Sum (page 106261) 64 8 3211 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106261x1_3 : Sum (page 106261) 32 40 (-3740) := join (a:=32) (n:=32) (m:=8) (z:=(-6951)) (w:=3211) p106261x1_2 p106261x2_3
private theorem p106261x0_3 : Sum (page 106261) 0 72 4867 := join (a:=0) (n:=32) (m:=40) (z:=8607) (w:=(-3740)) p106261x0_1 p106261x1_3
private theorem r106261 : Mixed 106261 106262 := rect_one (certify (K:=127) (blocks:=72) (s:=(-294)) (t:=4867) (by decide +kernel) s106261x0_1 p106261x0_3 (by decide +kernel))
private theorem g106261 : Mixed 106262 106273 := from_sparse (skip_interval (n:=11) (w:=0x801602018100e02028201202) (by decide +kernel))
private theorem s106273x0_1 : Sum (candidate 106273) 1 127 (-276) := checked (by decide +kernel)
private theorem p106273x0_1 : Sum (page 106273) 0 32 8643 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106273x1_2 : Sum (page 106273) 32 32 (-7011) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106273x2_3 : Sum (page 106273) 64 8 3217 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106273x1_3 : Sum (page 106273) 32 40 (-3794) := join (a:=32) (n:=32) (m:=8) (z:=(-7011)) (w:=3217) p106273x1_2 p106273x2_3
private theorem p106273x0_3 : Sum (page 106273) 0 72 4849 := join (a:=0) (n:=32) (m:=40) (z:=8643) (w:=(-3794)) p106273x0_1 p106273x1_3
private theorem r106273 : Mixed 106273 106274 := rect_one (certify (K:=127) (blocks:=72) (s:=(-276)) (t:=4849) (by decide +kernel) s106273x0_1 p106273x0_3 (by decide +kernel))
private theorem g106273 : Mixed 106274 106277 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s106277x0_1 : Sum (candidate 106277) 1 127 (-285) := checked (by decide +kernel)
private theorem p106277x0_1 : Sum (page 106277) 0 32 8619 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106277x1_2 : Sum (page 106277) 32 32 (-6988) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106277x2_3 : Sum (page 106277) 64 8 3227 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106277x1_3 : Sum (page 106277) 32 40 (-3761) := join (a:=32) (n:=32) (m:=8) (z:=(-6988)) (w:=3227) p106277x1_2 p106277x2_3
private theorem p106277x0_3 : Sum (page 106277) 0 72 4858 := join (a:=0) (n:=32) (m:=40) (z:=8619) (w:=(-3761)) p106277x0_1 p106277x1_3
private theorem r106277 : Mixed 106277 106278 := rect_one (certify (K:=127) (blocks:=72) (s:=(-285)) (t:=4858) (by decide +kernel) s106277x0_1 p106277x0_3 (by decide +kernel))
private theorem g106277 : Mixed 106278 106279 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s106279x0_1 : Sum (candidate 106279) 1 127 (-282) := checked (by decide +kernel)
private theorem p106279x0_1 : Sum (page 106279) 0 32 8613 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106279x1_2 : Sum (page 106279) 32 32 (-6988) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106279x2_3 : Sum (page 106279) 64 8 3230 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106279x1_3 : Sum (page 106279) 32 40 (-3758) := join (a:=32) (n:=32) (m:=8) (z:=(-6988)) (w:=3230) p106279x1_2 p106279x2_3
private theorem p106279x0_3 : Sum (page 106279) 0 72 4855 := join (a:=0) (n:=32) (m:=40) (z:=8613) (w:=(-3758)) p106279x0_1 p106279x1_3
private theorem r106279 : Mixed 106279 106280 := rect_one (certify (K:=127) (blocks:=72) (s:=(-282)) (t:=4855) (by decide +kernel) s106279x0_1 p106279x0_3 (by decide +kernel))
private theorem g106279 : Mixed 106280 106291 := from_sparse (skip_interval (n:=11) (w:=0x93a10018080a040b8081208) (by decide +kernel))
private theorem s106291x0_1 : Sum (candidate 106291) 1 127 (-304) := checked (by decide +kernel)
private theorem p106291x0_1 : Sum (page 106291) 0 32 8633 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106291x1_2 : Sum (page 106291) 32 32 (-6974) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106291x2_3 : Sum (page 106291) 64 8 3218 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106291x1_3 : Sum (page 106291) 32 40 (-3756) := join (a:=32) (n:=32) (m:=8) (z:=(-6974)) (w:=3218) p106291x1_2 p106291x2_3
private theorem p106291x0_3 : Sum (page 106291) 0 72 4877 := join (a:=0) (n:=32) (m:=40) (z:=8633) (w:=(-3756)) p106291x0_1 p106291x1_3
private theorem r106291 : Mixed 106291 106292 := rect_one (certify (K:=127) (blocks:=72) (s:=(-304)) (t:=4877) (by decide +kernel) s106291x0_1 p106291x0_3 (by decide +kernel))
private theorem g106291 : Mixed 106292 106297 := from_sparse (skip_interval (n:=5) (w:=0x8028080604) (by decide +kernel))
private theorem s106297x0_1 : Sum (candidate 106297) 1 127 (-307) := checked (by decide +kernel)
private theorem p106297x0_1 : Sum (page 106297) 0 32 8641 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106297x1_2 : Sum (page 106297) 32 32 (-6980) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106297x2_3 : Sum (page 106297) 64 8 3219 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106297x1_3 : Sum (page 106297) 32 40 (-3761) := join (a:=32) (n:=32) (m:=8) (z:=(-6980)) (w:=3219) p106297x1_2 p106297x2_3
private theorem p106297x0_3 : Sum (page 106297) 0 72 4880 := join (a:=0) (n:=32) (m:=40) (z:=8641) (w:=(-3761)) p106297x0_1 p106297x1_3
private theorem r106297 : Mixed 106297 106298 := rect_one (certify (K:=127) (blocks:=72) (s:=(-307)) (t:=4880) (by decide +kernel) s106297x0_1 p106297x0_3 (by decide +kernel))
private theorem g106297 : Mixed 106298 106303 := from_sparse (skip_interval (n:=5) (w:=0x2548103602) (by decide +kernel))
private theorem s106303x0_1 : Sum (candidate 106303) 1 127 (-317) := checked (by decide +kernel)
private theorem p106303x0_1 : Sum (page 106303) 0 32 8641 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106303x1_2 : Sum (page 106303) 32 32 (-6966) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106303x2_3 : Sum (page 106303) 64 8 3215 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106303x1_3 : Sum (page 106303) 32 40 (-3751) := join (a:=32) (n:=32) (m:=8) (z:=(-6966)) (w:=3215) p106303x1_2 p106303x2_3
private theorem p106303x0_3 : Sum (page 106303) 0 72 4890 := join (a:=0) (n:=32) (m:=40) (z:=8641) (w:=(-3751)) p106303x0_1 p106303x1_3
private theorem r106303 : Mixed 106303 106304 := rect_one (certify (K:=127) (blocks:=72) (s:=(-317)) (t:=4890) (by decide +kernel) s106303x0_1 p106303x0_3 (by decide +kernel))
private theorem g106303 : Mixed 106304 106307 := from_sparse (skip_interval (n:=3) (w:=0x80640) (by decide +kernel))
private theorem s106307x0_1 : Sum (candidate 106307) 1 127 (-323) := checked (by decide +kernel)
private theorem p106307x0_1 : Sum (page 106307) 0 32 8635 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106307x1_2 : Sum (page 106307) 32 32 (-6958) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106307x2_3 : Sum (page 106307) 64 8 3219 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106307x1_3 : Sum (page 106307) 32 40 (-3739) := join (a:=32) (n:=32) (m:=8) (z:=(-6958)) (w:=3219) p106307x1_2 p106307x2_3
private theorem p106307x0_3 : Sum (page 106307) 0 72 4896 := join (a:=0) (n:=32) (m:=40) (z:=8635) (w:=(-3739)) p106307x0_1 p106307x1_3
private theorem r106307 : Mixed 106307 106308 := rect_one (certify (K:=127) (blocks:=72) (s:=(-323)) (t:=4896) (by decide +kernel) s106307x0_1 p106307x0_3 (by decide +kernel))
private theorem g106307 : Mixed 106308 106319 := from_sparse (skip_interval (n:=11) (w:=0x81204028085208018080e04) (by decide +kernel))
private theorem s106319x0_1 : Sum (candidate 106319) 1 127 (-282) := checked (by decide +kernel)
private theorem p106319x0_1 : Sum (page 106319) 0 32 8626 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106319x1_2 : Sum (page 106319) 32 32 (-6993) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106319x2_3 : Sum (page 106319) 64 8 3222 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106319x1_3 : Sum (page 106319) 32 40 (-3771) := join (a:=32) (n:=32) (m:=8) (z:=(-6993)) (w:=3222) p106319x1_2 p106319x2_3
private theorem p106319x0_3 : Sum (page 106319) 0 72 4855 := join (a:=0) (n:=32) (m:=40) (z:=8626) (w:=(-3771)) p106319x0_1 p106319x1_3
private theorem r106319 : Mixed 106319 106320 := rect_one (certify (K:=127) (blocks:=72) (s:=(-282)) (t:=4855) (by decide +kernel) s106319x0_1 p106319x0_3 (by decide +kernel))
private theorem g106319 : Mixed 106320 106321 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s106321x0_1 : Sum (candidate 106321) 1 127 (-281) := checked (by decide +kernel)
private theorem p106321x0_1 : Sum (page 106321) 0 32 8626 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106321x1_2 : Sum (page 106321) 32 32 (-6997) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106321x2_3 : Sum (page 106321) 64 8 3225 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106321x1_3 : Sum (page 106321) 32 40 (-3772) := join (a:=32) (n:=32) (m:=8) (z:=(-6997)) (w:=3225) p106321x1_2 p106321x2_3
private theorem p106321x0_3 : Sum (page 106321) 0 72 4854 := join (a:=0) (n:=32) (m:=40) (z:=8626) (w:=(-3772)) p106321x0_1 p106321x1_3
private theorem r106321 : Mixed 106321 106322 := rect_one (certify (K:=127) (blocks:=72) (s:=(-281)) (t:=4854) (by decide +kernel) s106321x0_1 p106321x0_3 (by decide +kernel))
private theorem g106321 : Mixed 106322 106331 := from_sparse (skip_interval (n:=9) (w:=0x2018201a020c8100602) (by decide +kernel))
private theorem s106331x0_1 : Sum (candidate 106331) 1 127 (-255) := checked (by decide +kernel)
private theorem p106331x0_1 : Sum (page 106331) 0 32 8611 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106331x1_2 : Sum (page 106331) 32 32 (-7014) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106331x2_3 : Sum (page 106331) 64 8 3231 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106331x1_3 : Sum (page 106331) 32 40 (-3783) := join (a:=32) (n:=32) (m:=8) (z:=(-7014)) (w:=3231) p106331x1_2 p106331x2_3
private theorem p106331x0_3 : Sum (page 106331) 0 72 4828 := join (a:=0) (n:=32) (m:=40) (z:=8611) (w:=(-3783)) p106331x0_1 p106331x1_3
private theorem r106331 : Mixed 106331 106332 := rect_one (certify (K:=127) (blocks:=72) (s:=(-255)) (t:=4828) (by decide +kernel) s106331x0_1 p106331x0_3 (by decide +kernel))
private theorem g106331 : Mixed 106332 106349 := from_sparse (skip_interval (n:=17) (w:=0x4018080a08098080604158080e2004808e204) (by decide +kernel))
private theorem s106349x0_1 : Sum (candidate 106349) 1 127 (-265) := checked (by decide +kernel)
private theorem p106349x0_1 : Sum (page 106349) 0 32 8596 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106349x1_2 : Sum (page 106349) 32 32 (-6983) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106349x2_3 : Sum (page 106349) 64 8 3225 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106349x1_3 : Sum (page 106349) 32 40 (-3758) := join (a:=32) (n:=32) (m:=8) (z:=(-6983)) (w:=3225) p106349x1_2 p106349x2_3
private theorem p106349x0_3 : Sum (page 106349) 0 72 4838 := join (a:=0) (n:=32) (m:=40) (z:=8596) (w:=(-3758)) p106349x0_1 p106349x1_3
private theorem r106349 : Mixed 106349 106350 := rect_one (certify (K:=127) (blocks:=72) (s:=(-265)) (t:=4838) (by decide +kernel) s106349x0_1 p106349x0_3 (by decide +kernel))
private theorem g106349 : Mixed 106350 106357 := from_sparse (skip_interval (n:=7) (w:=0x100a02288400e02) (by decide +kernel))
private theorem s106357x0_1 : Sum (candidate 106357) 1 127 (-277) := checked (by decide +kernel)
private theorem p106357x0_1 : Sum (page 106357) 0 32 8616 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106357x1_2 : Sum (page 106357) 32 32 (-6978) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106357x2_3 : Sum (page 106357) 64 8 3212 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106357x1_3 : Sum (page 106357) 32 40 (-3766) := join (a:=32) (n:=32) (m:=8) (z:=(-6978)) (w:=3212) p106357x1_2 p106357x2_3
private theorem p106357x0_3 : Sum (page 106357) 0 72 4850 := join (a:=0) (n:=32) (m:=40) (z:=8616) (w:=(-3766)) p106357x0_1 p106357x1_3
private theorem r106357 : Mixed 106357 106358 := rect_one (certify (K:=127) (blocks:=72) (s:=(-277)) (t:=4850) (by decide +kernel) s106357x0_1 p106357x0_3 (by decide +kernel))
private theorem g106357 : Mixed 106358 106363 := from_sparse (skip_interval (n:=5) (w:=0x20f8200602) (by decide +kernel))
private theorem s106363x0_1 : Sum (candidate 106363) 1 127 (-285) := checked (by decide +kernel)
private theorem p106363x0_1 : Sum (page 106363) 0 32 8613 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106363x1_2 : Sum (page 106363) 32 32 (-6959) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106363x2_3 : Sum (page 106363) 64 8 3204 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106363x1_3 : Sum (page 106363) 32 40 (-3755) := join (a:=32) (n:=32) (m:=8) (z:=(-6959)) (w:=3204) p106363x1_2 p106363x2_3
private theorem p106363x0_3 : Sum (page 106363) 0 72 4858 := join (a:=0) (n:=32) (m:=40) (z:=8613) (w:=(-3755)) p106363x0_1 p106363x1_3
private theorem r106363 : Mixed 106363 106364 := rect_one (certify (K:=127) (blocks:=72) (s:=(-285)) (t:=4858) (by decide +kernel) s106363x0_1 p106363x0_3 (by decide +kernel))
private theorem g106363 : Mixed 106364 106367 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s106367x0_1 : Sum (candidate 106367) 1 127 (-298) := checked (by decide +kernel)
private theorem p106367x0_1 : Sum (page 106367) 0 32 8651 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106367x1_2 : Sum (page 106367) 32 32 (-6978) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106367x2_3 : Sum (page 106367) 64 8 3198 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106367x1_3 : Sum (page 106367) 32 40 (-3780) := join (a:=32) (n:=32) (m:=8) (z:=(-6978)) (w:=3198) p106367x1_2 p106367x2_3
private theorem p106367x0_3 : Sum (page 106367) 0 72 4871 := join (a:=0) (n:=32) (m:=40) (z:=8651) (w:=(-3780)) p106367x0_1 p106367x1_3
private theorem r106367 : Mixed 106367 106368 := rect_one (certify (K:=127) (blocks:=72) (s:=(-298)) (t:=4871) (by decide +kernel) s106367x0_1 p106367x0_3 (by decide +kernel))
private theorem g106367 : Mixed 106368 106373 := from_sparse (skip_interval (n:=5) (w:=0x4048082280) (by decide +kernel))
private theorem s106373x0_1 : Sum (candidate 106373) 1 127 (-314) := checked (by decide +kernel)
private theorem p106373x0_1 : Sum (page 106373) 0 32 8671 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106373x1_2 : Sum (page 106373) 32 32 (-6986) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106373x2_3 : Sum (page 106373) 64 8 3202 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106373x1_3 : Sum (page 106373) 32 40 (-3784) := join (a:=32) (n:=32) (m:=8) (z:=(-6986)) (w:=3202) p106373x1_2 p106373x2_3
private theorem p106373x0_3 : Sum (page 106373) 0 72 4887 := join (a:=0) (n:=32) (m:=40) (z:=8671) (w:=(-3784)) p106373x0_1 p106373x1_3
private theorem r106373 : Mixed 106373 106374 := rect_one (certify (K:=127) (blocks:=72) (s:=(-314)) (t:=4887) (by decide +kernel) s106373x0_1 p106373x0_3 (by decide +kernel))
private theorem g106373 : Mixed 106374 106391 := from_sparse (skip_interval (n:=17) (w:=0x2048117e0202840060205810620201820fa02) (by decide +kernel))
private theorem s106391x0_1 : Sum (candidate 106391) 1 127 (-317) := checked (by decide +kernel)
private theorem p106391x0_1 : Sum (page 106391) 0 32 8703 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106391x1_2 : Sum (page 106391) 32 32 (-7022) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106391x2_3 : Sum (page 106391) 64 8 3209 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106391x1_3 : Sum (page 106391) 32 40 (-3813) := join (a:=32) (n:=32) (m:=8) (z:=(-7022)) (w:=3209) p106391x1_2 p106391x2_3
private theorem p106391x0_3 : Sum (page 106391) 0 72 4890 := join (a:=0) (n:=32) (m:=40) (z:=8703) (w:=(-3813)) p106391x0_1 p106391x1_3
private theorem r106391 : Mixed 106391 106392 := rect_one (certify (K:=127) (blocks:=72) (s:=(-317)) (t:=4890) (by decide +kernel) s106391x0_1 p106391x0_3 (by decide +kernel))
private theorem g106391 : Mixed 106392 106397 := from_sparse (skip_interval (n:=5) (w:=0x4018080e08) (by decide +kernel))
private theorem s106397x0_1 : Sum (candidate 106397) 1 127 (-328) := checked (by decide +kernel)
private theorem p106397x0_1 : Sum (page 106397) 0 32 8703 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106397x1_2 : Sum (page 106397) 32 32 (-7010) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106397x2_3 : Sum (page 106397) 64 8 3208 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106397x1_3 : Sum (page 106397) 32 40 (-3802) := join (a:=32) (n:=32) (m:=8) (z:=(-7010)) (w:=3208) p106397x1_2 p106397x2_3
private theorem p106397x0_3 : Sum (page 106397) 0 72 4901 := join (a:=0) (n:=32) (m:=40) (z:=8703) (w:=(-3802)) p106397x0_1 p106397x1_3
private theorem r106397 : Mixed 106397 106398 := rect_one (certify (K:=127) (blocks:=72) (s:=(-328)) (t:=4901) (by decide +kernel) s106397x0_1 p106397x0_3 (by decide +kernel))
private theorem g106397 : Mixed 106398 106411 := from_sparse (skip_interval (n:=13) (w:=0x230820360202810160201880ce02) (by decide +kernel))
private theorem s106411x0_1 : Sum (candidate 106411) 1 127 (-329) := checked (by decide +kernel)
private theorem p106411x0_1 : Sum (page 106411) 0 32 8672 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106411x1_2 : Sum (page 106411) 32 32 (-6993) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106411x2_3 : Sum (page 106411) 64 8 3223 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106411x1_3 : Sum (page 106411) 32 40 (-3770) := join (a:=32) (n:=32) (m:=8) (z:=(-6993)) (w:=3223) p106411x1_2 p106411x2_3
private theorem p106411x0_3 : Sum (page 106411) 0 72 4902 := join (a:=0) (n:=32) (m:=40) (z:=8672) (w:=(-3770)) p106411x0_1 p106411x1_3
private theorem r106411 : Mixed 106411 106412 := rect_one (certify (K:=127) (blocks:=72) (s:=(-329)) (t:=4902) (by decide +kernel) s106411x0_1 p106411x0_3 (by decide +kernel))
private theorem g106411 : Mixed 106412 106417 := from_sparse (skip_interval (n:=5) (w:=0x10028080604) (by decide +kernel))
private theorem s106417x0_1 : Sum (candidate 106417) 1 127 (-317) := checked (by decide +kernel)
private theorem p106417x0_1 : Sum (page 106417) 0 32 8653 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106417x1_2 : Sum (page 106417) 32 32 (-6984) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106417x2_3 : Sum (page 106417) 64 8 3221 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106417x1_3 : Sum (page 106417) 32 40 (-3763) := join (a:=32) (n:=32) (m:=8) (z:=(-6984)) (w:=3221) p106417x1_2 p106417x2_3
private theorem p106417x0_3 : Sum (page 106417) 0 72 4890 := join (a:=0) (n:=32) (m:=40) (z:=8653) (w:=(-3763)) p106417x0_1 p106417x1_3
private theorem r106417 : Mixed 106417 106418 := rect_one (certify (K:=127) (blocks:=72) (s:=(-317)) (t:=4890) (by decide +kernel) s106417x0_1 p106417x0_3 (by decide +kernel))
private theorem g106417 : Mixed 106418 106427 := from_sparse (skip_interval (n:=9) (w:=0x2048203e02038100602) (by decide +kernel))
private theorem s106427x0_1 : Sum (candidate 106427) 1 127 (-327) := checked (by decide +kernel)
private theorem p106427x0_1 : Sum (page 106427) 0 32 8687 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106427x1_2 : Sum (page 106427) 32 32 (-6998) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106427x2_3 : Sum (page 106427) 64 8 3211 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106427x1_3 : Sum (page 106427) 32 40 (-3787) := join (a:=32) (n:=32) (m:=8) (z:=(-6998)) (w:=3211) p106427x1_2 p106427x2_3
private theorem p106427x0_3 : Sum (page 106427) 0 72 4900 := join (a:=0) (n:=32) (m:=40) (z:=8687) (w:=(-3787)) p106427x0_1 p106427x1_3
private theorem r106427 : Mixed 106427 106428 := rect_one (certify (K:=127) (blocks:=72) (s:=(-327)) (t:=4900) (by decide +kernel) s106427x0_1 p106427x0_3 (by decide +kernel))
private theorem g106427 : Mixed 106428 106433 := from_sparse (skip_interval (n:=5) (w:=0x40018088e04) (by decide +kernel))
private theorem s106433x0_1 : Sum (candidate 106433) 1 127 (-345) := checked (by decide +kernel)
private theorem p106433x0_1 : Sum (page 106433) 0 32 8688 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106433x1_2 : Sum (page 106433) 32 32 (-6978) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106433x2_3 : Sum (page 106433) 64 8 3208 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106433x1_3 : Sum (page 106433) 32 40 (-3770) := join (a:=32) (n:=32) (m:=8) (z:=(-6978)) (w:=3208) p106433x1_2 p106433x2_3
private theorem p106433x0_3 : Sum (page 106433) 0 72 4918 := join (a:=0) (n:=32) (m:=40) (z:=8688) (w:=(-3770)) p106433x0_1 p106433x1_3
private theorem r106433 : Mixed 106433 106434 := rect_one (certify (K:=127) (blocks:=72) (s:=(-345)) (t:=4918) (by decide +kernel) s106433x0_1 p106433x0_3 (by decide +kernel))
private theorem g106433 : Mixed 106434 106441 := from_sparse (skip_interval (n:=7) (w:=0x214602018100a02) (by decide +kernel))
private theorem s106441x0_1 : Sum (candidate 106441) 1 127 (-329) := checked (by decide +kernel)
private theorem p106441x0_1 : Sum (page 106441) 0 32 8698 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106441x1_2 : Sum (page 106441) 32 32 (-6997) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106441x2_3 : Sum (page 106441) 64 8 3201 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106441x1_3 : Sum (page 106441) 32 40 (-3796) := join (a:=32) (n:=32) (m:=8) (z:=(-6997)) (w:=3201) p106441x1_2 p106441x2_3
private theorem p106441x0_3 : Sum (page 106441) 0 72 4902 := join (a:=0) (n:=32) (m:=40) (z:=8698) (w:=(-3796)) p106441x0_1 p106441x1_3
private theorem r106441 : Mixed 106441 106442 := rect_one (certify (K:=127) (blocks:=72) (s:=(-329)) (t:=4902) (by decide +kernel) s106441x0_1 p106441x0_3 (by decide +kernel))
private theorem g106441 : Mixed 106442 106451 := from_sparse (skip_interval (n:=9) (w:=0x2018401602028101202) (by decide +kernel))
private theorem s106451x0_1 : Sum (candidate 106451) 1 127 (-311) := checked (by decide +kernel)
private theorem p106451x0_1 : Sum (page 106451) 0 32 8686 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106451x1_2 : Sum (page 106451) 32 32 (-7000) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106451x2_3 : Sum (page 106451) 64 8 3198 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106451x1_3 : Sum (page 106451) 32 40 (-3802) := join (a:=32) (n:=32) (m:=8) (z:=(-7000)) (w:=3198) p106451x1_2 p106451x2_3
private theorem p106451x0_3 : Sum (page 106451) 0 72 4884 := join (a:=0) (n:=32) (m:=40) (z:=8686) (w:=(-3802)) p106451x0_1 p106451x1_3
private theorem r106451 : Mixed 106451 106452 := rect_one (certify (K:=127) (blocks:=72) (s:=(-311)) (t:=4884) (by decide +kernel) s106451x0_1 p106451x0_3 (by decide +kernel))
private theorem g106451 : Mixed 106452 106453 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s106453x0_1 : Sum (candidate 106453) 1 127 (-314) := checked (by decide +kernel)
private theorem p106453x0_1 : Sum (page 106453) 0 32 8681 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106453x1_2 : Sum (page 106453) 32 32 (-6986) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106453x2_3 : Sum (page 106453) 64 8 3192 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106453x1_3 : Sum (page 106453) 32 40 (-3794) := join (a:=32) (n:=32) (m:=8) (z:=(-6986)) (w:=3192) p106453x1_2 p106453x2_3
private theorem p106453x0_3 : Sum (page 106453) 0 72 4887 := join (a:=0) (n:=32) (m:=40) (z:=8681) (w:=(-3794)) p106453x0_1 p106453x1_3
private theorem r106453 : Mixed 106453 106454 := rect_one (certify (K:=127) (blocks:=72) (s:=(-314)) (t:=4887) (by decide +kernel) s106453x0_1 p106453x0_3 (by decide +kernel))
private theorem g106453 : Mixed 106454 106487 := from_sparse (skip_interval (n:=33) (w:=0x2018101a02748401202188103202018202202058100602028800e020d8103a02068200602) (by decide +kernel))
private theorem s106487x0_1 : Sum (candidate 106487) 1 127 (-274) := checked (by decide +kernel)
private theorem p106487x0_1 : Sum (page 106487) 0 32 8645 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106487x1_2 : Sum (page 106487) 32 32 (-6984) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106487x2_3 : Sum (page 106487) 64 8 3186 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106487x1_3 : Sum (page 106487) 32 40 (-3798) := join (a:=32) (n:=32) (m:=8) (z:=(-6984)) (w:=3186) p106487x1_2 p106487x2_3
private theorem p106487x0_3 : Sum (page 106487) 0 72 4847 := join (a:=0) (n:=32) (m:=40) (z:=8645) (w:=(-3798)) p106487x0_1 p106487x1_3
private theorem r106487 : Mixed 106487 106488 := rect_one (certify (K:=127) (blocks:=72) (s:=(-274)) (t:=4847) (by decide +kernel) s106487x0_1 p106487x0_3 (by decide +kernel))
private theorem g106487 : Mixed 106488 106501 := from_sparse (skip_interval (n:=13) (w:=0x48c808120d02808da0401808a608) (by decide +kernel))
private theorem s106501x0_1 : Sum (candidate 106501) 1 127 (-271) := checked (by decide +kernel)
private theorem p106501x0_1 : Sum (page 106501) 0 32 8665 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106501x1_2 : Sum (page 106501) 32 32 (-7004) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106501x2_3 : Sum (page 106501) 64 8 3183 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106501x1_3 : Sum (page 106501) 32 40 (-3821) := join (a:=32) (n:=32) (m:=8) (z:=(-7004)) (w:=3183) p106501x1_2 p106501x2_3
private theorem p106501x0_3 : Sum (page 106501) 0 72 4844 := join (a:=0) (n:=32) (m:=40) (z:=8665) (w:=(-3821)) p106501x0_1 p106501x1_3
private theorem r106501 : Mixed 106501 106502 := rect_one (certify (K:=127) (blocks:=72) (s:=(-271)) (t:=4844) (by decide +kernel) s106501x0_1 p106501x0_3 (by decide +kernel))
private theorem g106501 : Mixed 106502 106531 := from_sparse (skip_interval (n:=29) (w:=0x29988006020c8104a02018200e020e810a202058405602018109202028200602) (by decide +kernel))
private theorem s106531x0_1 : Sum (candidate 106531) 1 127 (-232) := checked (by decide +kernel)
private theorem p106531x0_1 : Sum (page 106531) 0 32 8619 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106531x1_2 : Sum (page 106531) 32 32 (-6986) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106531x2_3 : Sum (page 106531) 64 8 3172 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106531x1_3 : Sum (page 106531) 32 40 (-3814) := join (a:=32) (n:=32) (m:=8) (z:=(-6986)) (w:=3172) p106531x1_2 p106531x2_3
private theorem p106531x0_3 : Sum (page 106531) 0 72 4805 := join (a:=0) (n:=32) (m:=40) (z:=8619) (w:=(-3814)) p106531x0_1 p106531x1_3
private theorem r106531 : Mixed 106531 106532 := rect_one (certify (K:=127) (blocks:=72) (s:=(-232)) (t:=4805) (by decide +kernel) s106531x0_1 p106531x0_3 (by decide +kernel))
private theorem g106531 : Mixed 106532 106537 := from_sparse (skip_interval (n:=5) (w:=0x8028081204) (by decide +kernel))
private theorem s106537x0_1 : Sum (candidate 106537) 1 127 (-234) := checked (by decide +kernel)
private theorem p106537x0_1 : Sum (page 106537) 0 32 8618 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106537x1_2 : Sum (page 106537) 32 32 (-6986) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106537x2_3 : Sum (page 106537) 64 8 3175 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106537x1_3 : Sum (page 106537) 32 40 (-3811) := join (a:=32) (n:=32) (m:=8) (z:=(-6986)) (w:=3175) p106537x1_2 p106537x2_3
private theorem p106537x0_3 : Sum (page 106537) 0 72 4807 := join (a:=0) (n:=32) (m:=40) (z:=8618) (w:=(-3811)) p106537x0_1 p106537x1_3
private theorem r106537 : Mixed 106537 106538 := rect_one (certify (K:=127) (blocks:=72) (s:=(-234)) (t:=4807) (by decide +kernel) s106537x0_1 p106537x0_3 (by decide +kernel))
private theorem g106537 : Mixed 106538 106541 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s106541x0_1 : Sum (candidate 106541) 1 127 (-236) := checked (by decide +kernel)
private theorem p106541x0_1 : Sum (page 106541) 0 32 8613 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106541x1_2 : Sum (page 106541) 32 32 (-6979) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106541x2_3 : Sum (page 106541) 64 8 3175 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106541x1_3 : Sum (page 106541) 32 40 (-3804) := join (a:=32) (n:=32) (m:=8) (z:=(-6979)) (w:=3175) p106541x1_2 p106541x2_3
private theorem p106541x0_3 : Sum (page 106541) 0 72 4809 := join (a:=0) (n:=32) (m:=40) (z:=8613) (w:=(-3804)) p106541x0_1 p106541x1_3
private theorem r106541 : Mixed 106541 106542 := rect_one (certify (K:=127) (blocks:=72) (s:=(-236)) (t:=4809) (by decide +kernel) s106541x0_1 p106541x0_3 (by decide +kernel))
private theorem g106541 : Mixed 106542 106543 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s106543x0_1 : Sum (candidate 106543) 1 127 (-243) := checked (by decide +kernel)
private theorem p106543x0_1 : Sum (page 106543) 0 32 8610 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106543x1_2 : Sum (page 106543) 32 32 (-6969) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106543x2_3 : Sum (page 106543) 64 8 3175 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106543x1_3 : Sum (page 106543) 32 40 (-3794) := join (a:=32) (n:=32) (m:=8) (z:=(-6969)) (w:=3175) p106543x1_2 p106543x2_3
private theorem p106543x0_3 : Sum (page 106543) 0 72 4816 := join (a:=0) (n:=32) (m:=40) (z:=8610) (w:=(-3794)) p106543x0_1 p106543x1_3
private theorem r106543 : Mixed 106543 106544 := rect_one (certify (K:=127) (blocks:=72) (s:=(-243)) (t:=4816) (by decide +kernel) s106543x0_1 p106543x0_3 (by decide +kernel))
private theorem g106543 : Mixed 106544 106591 := from_sparse (skip_interval (n:=47) (w:=0x80e04048080a081a8080604058098a100180822040980836081e8080a04018080e400b808060402808fe08048085e04038080610) (by decide +kernel))
private theorem s106591x0_1 : Sum (candidate 106591) 1 127 (-216) := checked (by decide +kernel)
private theorem p106591x0_1 : Sum (page 106591) 0 32 8608 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106591x1_2 : Sum (page 106591) 32 32 (-6986) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106591x2_3 : Sum (page 106591) 64 8 3167 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106591x1_3 : Sum (page 106591) 32 40 (-3819) := join (a:=32) (n:=32) (m:=8) (z:=(-6986)) (w:=3167) p106591x1_2 p106591x2_3
private theorem p106591x0_3 : Sum (page 106591) 0 72 4789 := join (a:=0) (n:=32) (m:=40) (z:=8608) (w:=(-3819)) p106591x0_1 p106591x1_3
private theorem r106591 : Mixed 106591 106592 := rect_one (certify (K:=127) (blocks:=72) (s:=(-216)) (t:=4789) (by decide +kernel) s106591x0_1 p106591x0_3 (by decide +kernel))
private theorem g106591 : Mixed 106592 106619 := from_sparse (skip_interval (n:=27) (w:=0x80608028081a0401808261008808120403808f208018084a04028080620) (by decide +kernel))
private theorem s106619x0_1 : Sum (candidate 106619) 1 127 (-245) := checked (by decide +kernel)
private theorem p106619x0_1 : Sum (page 106619) 0 32 8603 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106619x1_2 : Sum (page 106619) 32 32 (-6960) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106619x2_3 : Sum (page 106619) 64 8 3175 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106619x1_3 : Sum (page 106619) 32 40 (-3785) := join (a:=32) (n:=32) (m:=8) (z:=(-6960)) (w:=3175) p106619x1_2 p106619x2_3
private theorem p106619x0_3 : Sum (page 106619) 0 72 4818 := join (a:=0) (n:=32) (m:=40) (z:=8603) (w:=(-3785)) p106619x0_1 p106619x1_3
private theorem r106619 : Mixed 106619 106620 := rect_one (certify (K:=127) (blocks:=72) (s:=(-245)) (t:=4818) (by decide +kernel) s106619x0_1 p106619x0_3 (by decide +kernel))
private theorem g106619 : Mixed 106620 106621 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s106621x0_1 : Sum (candidate 106621) 1 127 (-243) := checked (by decide +kernel)
private theorem p106621x0_1 : Sum (page 106621) 0 32 8606 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106621x1_2 : Sum (page 106621) 32 32 (-6959) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106621x2_3 : Sum (page 106621) 64 8 3169 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106621x1_3 : Sum (page 106621) 32 40 (-3790) := join (a:=32) (n:=32) (m:=8) (z:=(-6959)) (w:=3169) p106621x1_2 p106621x2_3
private theorem p106621x0_3 : Sum (page 106621) 0 72 4816 := join (a:=0) (n:=32) (m:=40) (z:=8606) (w:=(-3790)) p106621x0_1 p106621x1_3
private theorem r106621 : Mixed 106621 106622 := rect_one (certify (K:=127) (blocks:=72) (s:=(-243)) (t:=4816) (by decide +kernel) s106621x0_1 p106621x0_3 (by decide +kernel))
private theorem g106621 : Mixed 106622 106627 := from_sparse (skip_interval (n:=5) (w:=0x23ea003602) (by decide +kernel))
private theorem s106627x0_1 : Sum (candidate 106627) 1 127 (-226) := checked (by decide +kernel)
private theorem p106627x0_1 : Sum (page 106627) 0 32 8584 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106627x1_2 : Sum (page 106627) 32 32 (-6954) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106627x2_3 : Sum (page 106627) 64 8 3169 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106627x1_3 : Sum (page 106627) 32 40 (-3785) := join (a:=32) (n:=32) (m:=8) (z:=(-6954)) (w:=3169) p106627x1_2 p106627x2_3
private theorem p106627x0_3 : Sum (page 106627) 0 72 4799 := join (a:=0) (n:=32) (m:=40) (z:=8584) (w:=(-3785)) p106627x0_1 p106627x1_3
private theorem r106627 : Mixed 106627 106628 := rect_one (certify (K:=127) (blocks:=72) (s:=(-226)) (t:=4799) (by decide +kernel) s106627x0_1 p106627x0_3 (by decide +kernel))
private theorem g106627 : Mixed 106628 106637 := from_sparse (skip_interval (n:=9) (w:=0x4018083a08038080604) (by decide +kernel))
private theorem s106637x0_1 : Sum (candidate 106637) 1 127 (-253) := checked (by decide +kernel)
private theorem p106637x0_1 : Sum (page 106637) 0 32 8624 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106637x1_2 : Sum (page 106637) 32 32 (-6969) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106637x2_3 : Sum (page 106637) 64 8 3171 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106637x1_3 : Sum (page 106637) 32 40 (-3798) := join (a:=32) (n:=32) (m:=8) (z:=(-6969)) (w:=3171) p106637x1_2 p106637x2_3
private theorem p106637x0_3 : Sum (page 106637) 0 72 4826 := join (a:=0) (n:=32) (m:=40) (z:=8624) (w:=(-3798)) p106637x0_1 p106637x1_3
private theorem r106637 : Mixed 106637 106638 := rect_one (certify (K:=127) (blocks:=72) (s:=(-253)) (t:=4826) (by decide +kernel) s106637x0_1 p106637x0_3 (by decide +kernel))
private theorem g106637 : Mixed 106638 106649 := from_sparse (skip_interval (n:=11) (w:=0x200602028105e02048415202) (by decide +kernel))
private theorem s106649x0_1 : Sum (candidate 106649) 1 127 (-261) := checked (by decide +kernel)
private theorem p106649x0_1 : Sum (page 106649) 0 32 8645 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106649x1_2 : Sum (page 106649) 32 32 (-6993) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106649x2_3 : Sum (page 106649) 64 8 3182 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p106649x1_3 : Sum (page 106649) 32 40 (-3811) := join (a:=32) (n:=32) (m:=8) (z:=(-6993)) (w:=3182) p106649x1_2 p106649x2_3
private theorem p106649x0_3 : Sum (page 106649) 0 72 4834 := join (a:=0) (n:=32) (m:=40) (z:=8645) (w:=(-3811)) p106649x0_1 p106649x1_3
private theorem r106649 : Mixed 106649 106650 := rect_one (certify (K:=127) (blocks:=72) (s:=(-261)) (t:=4834) (by decide +kernel) s106649x0_1 p106649x0_3 (by decide +kernel))
private theorem g106649 : Mixed 106650 106657 := from_sparse (skip_interval (n:=7) (w:=0x800a02018102e02) (by decide +kernel))
private theorem h0_1 : Mixed 106123 106124 := r106123
private theorem h1_2 : Mixed 106124 106129 := g106123
private theorem h2_3 : Mixed 106129 106130 := r106129
private theorem h1_3 : Mixed 106124 106130 := mixed_join (b:=106129) h1_2 h2_3
private theorem h0_3 : Mixed 106123 106130 := mixed_join (b:=106124) h0_1 h1_3
private theorem h3_4 : Mixed 106130 106163 := g106129
private theorem h4_5 : Mixed 106163 106164 := r106163
private theorem h5_6 : Mixed 106164 106181 := g106163
private theorem h4_6 : Mixed 106163 106181 := mixed_join (b:=106164) h4_5 h5_6
private theorem h3_6 : Mixed 106130 106181 := mixed_join (b:=106163) h3_4 h4_6
private theorem h0_6 : Mixed 106123 106181 := mixed_join (b:=106130) h0_3 h3_6
private theorem h6_7 : Mixed 106181 106182 := r106181
private theorem h7_8 : Mixed 106182 106187 := g106181
private theorem h8_9 : Mixed 106187 106188 := r106187
private theorem h7_9 : Mixed 106182 106188 := mixed_join (b:=106187) h7_8 h8_9
private theorem h6_9 : Mixed 106181 106188 := mixed_join (b:=106182) h6_7 h7_9
private theorem h9_10 : Mixed 106188 106189 := g106187
private theorem h10_11 : Mixed 106189 106190 := r106189
private theorem h11_12 : Mixed 106190 106207 := g106189
private theorem h10_12 : Mixed 106189 106207 := mixed_join (b:=106190) h10_11 h11_12
private theorem h9_12 : Mixed 106188 106207 := mixed_join (b:=106189) h9_10 h10_12
private theorem h6_12 : Mixed 106181 106207 := mixed_join (b:=106188) h6_9 h9_12
private theorem h0_12 : Mixed 106123 106207 := mixed_join (b:=106181) h0_6 h6_12
private theorem h12_13 : Mixed 106207 106208 := r106207
private theorem h13_14 : Mixed 106208 106213 := g106207
private theorem h14_15 : Mixed 106213 106214 := r106213
private theorem h13_15 : Mixed 106208 106214 := mixed_join (b:=106213) h13_14 h14_15
private theorem h12_15 : Mixed 106207 106214 := mixed_join (b:=106208) h12_13 h13_15
private theorem h15_16 : Mixed 106214 106217 := g106213
private theorem h16_17 : Mixed 106217 106218 := r106217
private theorem h17_18 : Mixed 106218 106219 := g106217
private theorem h16_18 : Mixed 106217 106219 := mixed_join (b:=106218) h16_17 h17_18
private theorem h15_18 : Mixed 106214 106219 := mixed_join (b:=106217) h15_16 h16_18
private theorem h12_18 : Mixed 106207 106219 := mixed_join (b:=106214) h12_15 h15_18
private theorem h18_19 : Mixed 106219 106220 := r106219
private theorem h19_20 : Mixed 106220 106243 := g106219
private theorem h20_21 : Mixed 106243 106244 := r106243
private theorem h19_21 : Mixed 106220 106244 := mixed_join (b:=106243) h19_20 h20_21
private theorem h18_21 : Mixed 106219 106244 := mixed_join (b:=106220) h18_19 h19_21
private theorem h21_22 : Mixed 106244 106261 := g106243
private theorem h22_23 : Mixed 106261 106262 := r106261
private theorem h23_24 : Mixed 106262 106273 := g106261
private theorem h22_24 : Mixed 106261 106273 := mixed_join (b:=106262) h22_23 h23_24
private theorem h21_24 : Mixed 106244 106273 := mixed_join (b:=106261) h21_22 h22_24
private theorem h18_24 : Mixed 106219 106273 := mixed_join (b:=106244) h18_21 h21_24
private theorem h12_24 : Mixed 106207 106273 := mixed_join (b:=106219) h12_18 h18_24
private theorem h0_24 : Mixed 106123 106273 := mixed_join (b:=106207) h0_12 h12_24
private theorem h24_25 : Mixed 106273 106274 := r106273
private theorem h25_26 : Mixed 106274 106277 := g106273
private theorem h26_27 : Mixed 106277 106278 := r106277
private theorem h25_27 : Mixed 106274 106278 := mixed_join (b:=106277) h25_26 h26_27
private theorem h24_27 : Mixed 106273 106278 := mixed_join (b:=106274) h24_25 h25_27
private theorem h27_28 : Mixed 106278 106279 := g106277
private theorem h28_29 : Mixed 106279 106280 := r106279
private theorem h29_30 : Mixed 106280 106291 := g106279
private theorem h28_30 : Mixed 106279 106291 := mixed_join (b:=106280) h28_29 h29_30
private theorem h27_30 : Mixed 106278 106291 := mixed_join (b:=106279) h27_28 h28_30
private theorem h24_30 : Mixed 106273 106291 := mixed_join (b:=106278) h24_27 h27_30
private theorem h30_31 : Mixed 106291 106292 := r106291
private theorem h31_32 : Mixed 106292 106297 := g106291
private theorem h32_33 : Mixed 106297 106298 := r106297
private theorem h31_33 : Mixed 106292 106298 := mixed_join (b:=106297) h31_32 h32_33
private theorem h30_33 : Mixed 106291 106298 := mixed_join (b:=106292) h30_31 h31_33
private theorem h33_34 : Mixed 106298 106303 := g106297
private theorem h34_35 : Mixed 106303 106304 := r106303
private theorem h35_36 : Mixed 106304 106307 := g106303
private theorem h34_36 : Mixed 106303 106307 := mixed_join (b:=106304) h34_35 h35_36
private theorem h33_36 : Mixed 106298 106307 := mixed_join (b:=106303) h33_34 h34_36
private theorem h30_36 : Mixed 106291 106307 := mixed_join (b:=106298) h30_33 h33_36
private theorem h24_36 : Mixed 106273 106307 := mixed_join (b:=106291) h24_30 h30_36
private theorem h36_37 : Mixed 106307 106308 := r106307
private theorem h37_38 : Mixed 106308 106319 := g106307
private theorem h38_39 : Mixed 106319 106320 := r106319
private theorem h37_39 : Mixed 106308 106320 := mixed_join (b:=106319) h37_38 h38_39
private theorem h36_39 : Mixed 106307 106320 := mixed_join (b:=106308) h36_37 h37_39
private theorem h39_40 : Mixed 106320 106321 := g106319
private theorem h40_41 : Mixed 106321 106322 := r106321
private theorem h41_42 : Mixed 106322 106331 := g106321
private theorem h40_42 : Mixed 106321 106331 := mixed_join (b:=106322) h40_41 h41_42
private theorem h39_42 : Mixed 106320 106331 := mixed_join (b:=106321) h39_40 h40_42
private theorem h36_42 : Mixed 106307 106331 := mixed_join (b:=106320) h36_39 h39_42
private theorem h42_43 : Mixed 106331 106332 := r106331
private theorem h43_44 : Mixed 106332 106349 := g106331
private theorem h44_45 : Mixed 106349 106350 := r106349
private theorem h43_45 : Mixed 106332 106350 := mixed_join (b:=106349) h43_44 h44_45
private theorem h42_45 : Mixed 106331 106350 := mixed_join (b:=106332) h42_43 h43_45
private theorem h45_46 : Mixed 106350 106357 := g106349
private theorem h46_47 : Mixed 106357 106358 := r106357
private theorem h47_48 : Mixed 106358 106363 := g106357
private theorem h46_48 : Mixed 106357 106363 := mixed_join (b:=106358) h46_47 h47_48
private theorem h45_48 : Mixed 106350 106363 := mixed_join (b:=106357) h45_46 h46_48
private theorem h42_48 : Mixed 106331 106363 := mixed_join (b:=106350) h42_45 h45_48
private theorem h36_48 : Mixed 106307 106363 := mixed_join (b:=106331) h36_42 h42_48
private theorem h24_48 : Mixed 106273 106363 := mixed_join (b:=106307) h24_36 h36_48
private theorem h0_48 : Mixed 106123 106363 := mixed_join (b:=106273) h0_24 h24_48
private theorem h48_49 : Mixed 106363 106364 := r106363
private theorem h49_50 : Mixed 106364 106367 := g106363
private theorem h50_51 : Mixed 106367 106368 := r106367
private theorem h49_51 : Mixed 106364 106368 := mixed_join (b:=106367) h49_50 h50_51
private theorem h48_51 : Mixed 106363 106368 := mixed_join (b:=106364) h48_49 h49_51
private theorem h51_52 : Mixed 106368 106373 := g106367
private theorem h52_53 : Mixed 106373 106374 := r106373
private theorem h53_54 : Mixed 106374 106391 := g106373
private theorem h52_54 : Mixed 106373 106391 := mixed_join (b:=106374) h52_53 h53_54
private theorem h51_54 : Mixed 106368 106391 := mixed_join (b:=106373) h51_52 h52_54
private theorem h48_54 : Mixed 106363 106391 := mixed_join (b:=106368) h48_51 h51_54
private theorem h54_55 : Mixed 106391 106392 := r106391
private theorem h55_56 : Mixed 106392 106397 := g106391
private theorem h56_57 : Mixed 106397 106398 := r106397
private theorem h55_57 : Mixed 106392 106398 := mixed_join (b:=106397) h55_56 h56_57
private theorem h54_57 : Mixed 106391 106398 := mixed_join (b:=106392) h54_55 h55_57
private theorem h57_58 : Mixed 106398 106411 := g106397
private theorem h58_59 : Mixed 106411 106412 := r106411
private theorem h59_60 : Mixed 106412 106417 := g106411
private theorem h58_60 : Mixed 106411 106417 := mixed_join (b:=106412) h58_59 h59_60
private theorem h57_60 : Mixed 106398 106417 := mixed_join (b:=106411) h57_58 h58_60
private theorem h54_60 : Mixed 106391 106417 := mixed_join (b:=106398) h54_57 h57_60
private theorem h48_60 : Mixed 106363 106417 := mixed_join (b:=106391) h48_54 h54_60
private theorem h60_61 : Mixed 106417 106418 := r106417
private theorem h61_62 : Mixed 106418 106427 := g106417
private theorem h62_63 : Mixed 106427 106428 := r106427
private theorem h61_63 : Mixed 106418 106428 := mixed_join (b:=106427) h61_62 h62_63
private theorem h60_63 : Mixed 106417 106428 := mixed_join (b:=106418) h60_61 h61_63
private theorem h63_64 : Mixed 106428 106433 := g106427
private theorem h64_65 : Mixed 106433 106434 := r106433
private theorem h65_66 : Mixed 106434 106441 := g106433
private theorem h64_66 : Mixed 106433 106441 := mixed_join (b:=106434) h64_65 h65_66
private theorem h63_66 : Mixed 106428 106441 := mixed_join (b:=106433) h63_64 h64_66
private theorem h60_66 : Mixed 106417 106441 := mixed_join (b:=106428) h60_63 h63_66
private theorem h66_67 : Mixed 106441 106442 := r106441
private theorem h67_68 : Mixed 106442 106451 := g106441
private theorem h68_69 : Mixed 106451 106452 := r106451
private theorem h67_69 : Mixed 106442 106452 := mixed_join (b:=106451) h67_68 h68_69
private theorem h66_69 : Mixed 106441 106452 := mixed_join (b:=106442) h66_67 h67_69
private theorem h69_70 : Mixed 106452 106453 := g106451
private theorem h70_71 : Mixed 106453 106454 := r106453
private theorem h71_72 : Mixed 106454 106487 := g106453
private theorem h70_72 : Mixed 106453 106487 := mixed_join (b:=106454) h70_71 h71_72
private theorem h69_72 : Mixed 106452 106487 := mixed_join (b:=106453) h69_70 h70_72
private theorem h66_72 : Mixed 106441 106487 := mixed_join (b:=106452) h66_69 h69_72
private theorem h60_72 : Mixed 106417 106487 := mixed_join (b:=106441) h60_66 h66_72
private theorem h48_72 : Mixed 106363 106487 := mixed_join (b:=106417) h48_60 h60_72
private theorem h72_73 : Mixed 106487 106488 := r106487
private theorem h73_74 : Mixed 106488 106501 := g106487
private theorem h74_75 : Mixed 106501 106502 := r106501
private theorem h73_75 : Mixed 106488 106502 := mixed_join (b:=106501) h73_74 h74_75
private theorem h72_75 : Mixed 106487 106502 := mixed_join (b:=106488) h72_73 h73_75
private theorem h75_76 : Mixed 106502 106531 := g106501
private theorem h76_77 : Mixed 106531 106532 := r106531
private theorem h77_78 : Mixed 106532 106537 := g106531
private theorem h76_78 : Mixed 106531 106537 := mixed_join (b:=106532) h76_77 h77_78
private theorem h75_78 : Mixed 106502 106537 := mixed_join (b:=106531) h75_76 h76_78
private theorem h72_78 : Mixed 106487 106537 := mixed_join (b:=106502) h72_75 h75_78
private theorem h78_79 : Mixed 106537 106538 := r106537
private theorem h79_80 : Mixed 106538 106541 := g106537
private theorem h80_81 : Mixed 106541 106542 := r106541
private theorem h79_81 : Mixed 106538 106542 := mixed_join (b:=106541) h79_80 h80_81
private theorem h78_81 : Mixed 106537 106542 := mixed_join (b:=106538) h78_79 h79_81
private theorem h81_82 : Mixed 106542 106543 := g106541
private theorem h82_83 : Mixed 106543 106544 := r106543
private theorem h83_84 : Mixed 106544 106591 := g106543
private theorem h82_84 : Mixed 106543 106591 := mixed_join (b:=106544) h82_83 h83_84
private theorem h81_84 : Mixed 106542 106591 := mixed_join (b:=106543) h81_82 h82_84
private theorem h78_84 : Mixed 106537 106591 := mixed_join (b:=106542) h78_81 h81_84
private theorem h72_84 : Mixed 106487 106591 := mixed_join (b:=106537) h72_78 h78_84
private theorem h84_85 : Mixed 106591 106592 := r106591
private theorem h85_86 : Mixed 106592 106619 := g106591
private theorem h86_87 : Mixed 106619 106620 := r106619
private theorem h85_87 : Mixed 106592 106620 := mixed_join (b:=106619) h85_86 h86_87
private theorem h84_87 : Mixed 106591 106620 := mixed_join (b:=106592) h84_85 h85_87
private theorem h87_88 : Mixed 106620 106621 := g106619
private theorem h88_89 : Mixed 106621 106622 := r106621
private theorem h89_90 : Mixed 106622 106627 := g106621
private theorem h88_90 : Mixed 106621 106627 := mixed_join (b:=106622) h88_89 h89_90
private theorem h87_90 : Mixed 106620 106627 := mixed_join (b:=106621) h87_88 h88_90
private theorem h84_90 : Mixed 106591 106627 := mixed_join (b:=106620) h84_87 h87_90
private theorem h90_91 : Mixed 106627 106628 := r106627
private theorem h91_92 : Mixed 106628 106637 := g106627
private theorem h92_93 : Mixed 106637 106638 := r106637
private theorem h91_93 : Mixed 106628 106638 := mixed_join (b:=106637) h91_92 h92_93
private theorem h90_93 : Mixed 106627 106638 := mixed_join (b:=106628) h90_91 h91_93
private theorem h93_94 : Mixed 106638 106649 := g106637
private theorem h94_95 : Mixed 106649 106650 := r106649
private theorem h95_96 : Mixed 106650 106657 := g106649
private theorem h94_96 : Mixed 106649 106657 := mixed_join (b:=106650) h94_95 h95_96
private theorem h93_96 : Mixed 106638 106657 := mixed_join (b:=106649) h93_94 h94_96
private theorem h90_96 : Mixed 106627 106657 := mixed_join (b:=106638) h90_93 h93_96
private theorem h84_96 : Mixed 106591 106657 := mixed_join (b:=106627) h84_90 h90_96
private theorem h72_96 : Mixed 106487 106657 := mixed_join (b:=106591) h72_84 h84_96
private theorem h48_96 : Mixed 106363 106657 := mixed_join (b:=106487) h48_72 h72_96
private theorem h0_96 : Mixed 106123 106657 := mixed_join (b:=106363) h0_48 h48_96
public theorem rows : Mixed 106123 106657 := h0_96
end ButheNumeric.Rect.RectGroup213
