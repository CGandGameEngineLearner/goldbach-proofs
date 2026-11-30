module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup221
private theorem s110581x0_1 : Sum (candidate 110581) 1 124 (-306) := checked (by decide +kernel)
private theorem p110581x0_1 : Sum (page 110581) 0 32 8351 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110581x1_2 : Sum (page 110581) 32 32 (-6661) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110581x2_3 : Sum (page 110581) 64 7 3081 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110581x1_3 : Sum (page 110581) 32 39 (-3580) := join (a:=32) (n:=32) (m:=7) (z:=(-6661)) (w:=3081) p110581x1_2 p110581x2_3
private theorem p110581x0_3 : Sum (page 110581) 0 71 4771 := join (a:=0) (n:=32) (m:=39) (z:=8351) (w:=(-3580)) p110581x0_1 p110581x1_3
private theorem r110581 : Mixed 110581 110582 := rect_one (certify (K:=124) (blocks:=71) (s:=(-306)) (t:=4771) (by decide +kernel) s110581x0_1 p110581x0_3 (by decide +kernel))
private theorem g110581 : Mixed 110582 110587 := from_sparse (skip_interval (n:=5) (w:=0x2028201202) (by decide +kernel))
private theorem s110587x0_1 : Sum (candidate 110587) 1 124 (-290) := checked (by decide +kernel)
private theorem p110587x0_1 : Sum (page 110587) 0 32 8337 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110587x1_2 : Sum (page 110587) 32 32 (-6667) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110587x2_3 : Sum (page 110587) 64 7 3085 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110587x1_3 : Sum (page 110587) 32 39 (-3582) := join (a:=32) (n:=32) (m:=7) (z:=(-6667)) (w:=3085) p110587x1_2 p110587x2_3
private theorem p110587x0_3 : Sum (page 110587) 0 71 4755 := join (a:=0) (n:=32) (m:=39) (z:=8337) (w:=(-3582)) p110587x0_1 p110587x1_3
private theorem r110587 : Mixed 110587 110588 := rect_one (certify (K:=124) (blocks:=71) (s:=(-290)) (t:=4755) (by decide +kernel) s110587x0_1 p110587x0_3 (by decide +kernel))
private theorem g110587 : Mixed 110588 110597 := from_sparse (skip_interval (n:=9) (w:=0x401808621b068080604) (by decide +kernel))
private theorem s110597x0_1 : Sum (candidate 110597) 1 124 (-290) := checked (by decide +kernel)
private theorem p110597x0_1 : Sum (page 110597) 0 32 8339 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110597x1_2 : Sum (page 110597) 32 32 (-6673) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110597x2_3 : Sum (page 110597) 64 7 3089 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110597x1_3 : Sum (page 110597) 32 39 (-3584) := join (a:=32) (n:=32) (m:=7) (z:=(-6673)) (w:=3089) p110597x1_2 p110597x2_3
private theorem p110597x0_3 : Sum (page 110597) 0 71 4755 := join (a:=0) (n:=32) (m:=39) (z:=8339) (w:=(-3584)) p110597x0_1 p110597x1_3
private theorem r110597 : Mixed 110597 110598 := rect_one (certify (K:=124) (blocks:=71) (s:=(-290)) (t:=4755) (by decide +kernel) s110597x0_1 p110597x0_3 (by decide +kernel))
private theorem g110597 : Mixed 110598 110603 := from_sparse (skip_interval (n:=5) (w:=0x2048202602) (by decide +kernel))
private theorem s110603x0_1 : Sum (candidate 110603) 1 124 (-299) := checked (by decide +kernel)
private theorem p110603x0_1 : Sum (page 110603) 0 32 8365 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110603x1_2 : Sum (page 110603) 32 32 (-6690) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110603x2_3 : Sum (page 110603) 64 7 3089 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110603x1_3 : Sum (page 110603) 32 39 (-3601) := join (a:=32) (n:=32) (m:=7) (z:=(-6690)) (w:=3089) p110603x1_2 p110603x2_3
private theorem p110603x0_3 : Sum (page 110603) 0 71 4764 := join (a:=0) (n:=32) (m:=39) (z:=8365) (w:=(-3601)) p110603x0_1 p110603x1_3
private theorem r110603 : Mixed 110603 110604 := rect_one (certify (K:=124) (blocks:=71) (s:=(-299)) (t:=4764) (by decide +kernel) s110603x0_1 p110603x0_3 (by decide +kernel))
private theorem g110603 : Mixed 110604 110609 := from_sparse (skip_interval (n:=5) (w:=0x10018080a04) (by decide +kernel))
private theorem s110609x0_1 : Sum (candidate 110609) 1 124 (-269) := checked (by decide +kernel)
private theorem p110609x0_1 : Sum (page 110609) 0 32 8361 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110609x1_2 : Sum (page 110609) 32 32 (-6711) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110609x2_3 : Sum (page 110609) 64 7 3084 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110609x1_3 : Sum (page 110609) 32 39 (-3627) := join (a:=32) (n:=32) (m:=7) (z:=(-6711)) (w:=3084) p110609x1_2 p110609x2_3
private theorem p110609x0_3 : Sum (page 110609) 0 71 4734 := join (a:=0) (n:=32) (m:=39) (z:=8361) (w:=(-3627)) p110609x0_1 p110609x1_3
private theorem r110609 : Mixed 110609 110610 := rect_one (certify (K:=124) (blocks:=71) (s:=(-269)) (t:=4734) (by decide +kernel) s110609x0_1 p110609x0_3 (by decide +kernel))
private theorem g110609 : Mixed 110610 110623 := from_sparse (skip_interval (n:=13) (w:=0x2038103602068200a02018106a02) (by decide +kernel))
private theorem s110623x0_1 : Sum (candidate 110623) 1 124 (-276) := checked (by decide +kernel)
private theorem p110623x0_1 : Sum (page 110623) 0 32 8342 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110623x1_2 : Sum (page 110623) 32 32 (-6686) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110623x2_3 : Sum (page 110623) 64 7 3085 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110623x1_3 : Sum (page 110623) 32 39 (-3601) := join (a:=32) (n:=32) (m:=7) (z:=(-6686)) (w:=3085) p110623x1_2 p110623x2_3
private theorem p110623x0_3 : Sum (page 110623) 0 71 4741 := join (a:=0) (n:=32) (m:=39) (z:=8342) (w:=(-3601)) p110623x0_1 p110623x1_3
private theorem r110623 : Mixed 110623 110624 := rect_one (certify (K:=124) (blocks:=71) (s:=(-276)) (t:=4741) (by decide +kernel) s110623x0_1 p110623x0_3 (by decide +kernel))
private theorem g110623 : Mixed 110624 110629 := from_sparse (skip_interval (n:=5) (w:=0x4058080620) (by decide +kernel))
private theorem s110629x0_1 : Sum (candidate 110629) 1 124 (-273) := checked (by decide +kernel)
private theorem p110629x0_1 : Sum (page 110629) 0 32 8344 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110629x1_2 : Sum (page 110629) 32 32 (-6694) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110629x2_3 : Sum (page 110629) 64 7 3088 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110629x1_3 : Sum (page 110629) 32 39 (-3606) := join (a:=32) (n:=32) (m:=7) (z:=(-6694)) (w:=3088) p110629x1_2 p110629x2_3
private theorem p110629x0_3 : Sum (page 110629) 0 71 4738 := join (a:=0) (n:=32) (m:=39) (z:=8344) (w:=(-3606)) p110629x0_1 p110629x1_3
private theorem r110629 : Mixed 110629 110630 := rect_one (certify (K:=124) (blocks:=71) (s:=(-273)) (t:=4738) (by decide +kernel) s110629x0_1 p110629x0_3 (by decide +kernel))
private theorem g110629 : Mixed 110630 110641 := from_sparse (skip_interval (n:=11) (w:=0x403e02048100a029e8200602) (by decide +kernel))
private theorem s110641x0_1 : Sum (candidate 110641) 1 124 (-251) := checked (by decide +kernel)
private theorem p110641x0_1 : Sum (page 110641) 0 32 8319 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110641x1_2 : Sum (page 110641) 32 32 (-6683) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110641x2_3 : Sum (page 110641) 64 7 3080 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110641x1_3 : Sum (page 110641) 32 39 (-3603) := join (a:=32) (n:=32) (m:=7) (z:=(-6683)) (w:=3080) p110641x1_2 p110641x2_3
private theorem p110641x0_3 : Sum (page 110641) 0 71 4716 := join (a:=0) (n:=32) (m:=39) (z:=8319) (w:=(-3603)) p110641x0_1 p110641x1_3
private theorem r110641 : Mixed 110641 110642 := rect_one (certify (K:=124) (blocks:=71) (s:=(-251)) (t:=4716) (by decide +kernel) s110641x0_1 p110641x0_3 (by decide +kernel))
private theorem g110641 : Mixed 110642 110647 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s110647x0_1 : Sum (candidate 110647) 1 124 (-236) := checked (by decide +kernel)
private theorem p110647x0_1 : Sum (page 110647) 0 32 8302 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110647x1_2 : Sum (page 110647) 32 32 (-6678) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110647x2_3 : Sum (page 110647) 64 7 3077 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110647x1_3 : Sum (page 110647) 32 39 (-3601) := join (a:=32) (n:=32) (m:=7) (z:=(-6678)) (w:=3077) p110647x1_2 p110647x2_3
private theorem p110647x0_3 : Sum (page 110647) 0 71 4701 := join (a:=0) (n:=32) (m:=39) (z:=8302) (w:=(-3601)) p110647x0_1 p110647x1_3
private theorem r110647 : Mixed 110647 110648 := rect_one (certify (K:=124) (blocks:=71) (s:=(-236)) (t:=4701) (by decide +kernel) s110647x0_1 p110647x0_3 (by decide +kernel))
private theorem g110647 : Mixed 110648 110651 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s110651x0_1 : Sum (candidate 110651) 1 124 (-220) := checked (by decide +kernel)
private theorem p110651x0_1 : Sum (page 110651) 0 32 8271 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110651x1_2 : Sum (page 110651) 32 32 (-6662) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110651x2_3 : Sum (page 110651) 64 7 3076 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110651x1_3 : Sum (page 110651) 32 39 (-3586) := join (a:=32) (n:=32) (m:=7) (z:=(-6662)) (w:=3076) p110651x1_2 p110651x2_3
private theorem p110651x0_3 : Sum (page 110651) 0 71 4685 := join (a:=0) (n:=32) (m:=39) (z:=8271) (w:=(-3586)) p110651x0_1 p110651x1_3
private theorem r110651 : Mixed 110651 110652 := rect_one (certify (K:=124) (blocks:=71) (s:=(-220)) (t:=4685) (by decide +kernel) s110651x0_1 p110651x0_3 (by decide +kernel))
private theorem g110651 : Mixed 110652 110681 := from_sparse (skip_interval (n:=29) (w:=0x8018080e040c8083610058081a04018080a0803808060414809de40048082204) (by decide +kernel))
private theorem s110681x0_1 : Sum (candidate 110681) 1 124 (-207) := checked (by decide +kernel)
private theorem p110681x0_1 : Sum (page 110681) 0 32 8259 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110681x1_2 : Sum (page 110681) 32 32 (-6667) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110681x2_3 : Sum (page 110681) 64 7 3080 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110681x1_3 : Sum (page 110681) 32 39 (-3587) := join (a:=32) (n:=32) (m:=7) (z:=(-6667)) (w:=3080) p110681x1_2 p110681x2_3
private theorem p110681x0_3 : Sum (page 110681) 0 71 4672 := join (a:=0) (n:=32) (m:=39) (z:=8259) (w:=(-3587)) p110681x0_1 p110681x1_3
private theorem r110681 : Mixed 110681 110682 := rect_one (certify (K:=124) (blocks:=71) (s:=(-207)) (t:=4672) (by decide +kernel) s110681x0_1 p110681x0_3 (by decide +kernel))
private theorem g110681 : Mixed 110682 110711 := from_sparse (skip_interval (n:=29) (w:=0x2048112a020284006020f8102e02018200a02058101202238824202018112e02) (by decide +kernel))
private theorem s110711x0_1 : Sum (candidate 110711) 1 124 (-187) := checked (by decide +kernel)
private theorem p110711x0_1 : Sum (page 110711) 0 32 8287 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110711x1_2 : Sum (page 110711) 32 32 (-6715) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110711x2_3 : Sum (page 110711) 64 7 3080 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110711x1_3 : Sum (page 110711) 32 39 (-3635) := join (a:=32) (n:=32) (m:=7) (z:=(-6715)) (w:=3080) p110711x1_2 p110711x2_3
private theorem p110711x0_3 : Sum (page 110711) 0 71 4652 := join (a:=0) (n:=32) (m:=39) (z:=8287) (w:=(-3635)) p110711x0_1 p110711x1_3
private theorem r110711 : Mixed 110711 110712 := rect_one (certify (K:=124) (blocks:=71) (s:=(-187)) (t:=4652) (by decide +kernel) s110711x0_1 p110711x0_3 (by decide +kernel))
private theorem g110711 : Mixed 110712 110729 := from_sparse (skip_interval (n:=17) (w:=0x8288083204838080680038086a04018082608) (by decide +kernel))
private theorem s110729x0_1 : Sum (candidate 110729) 1 124 (-152) := checked (by decide +kernel)
private theorem p110729x0_1 : Sum (page 110729) 0 32 8269 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110729x1_2 : Sum (page 110729) 32 32 (-6724) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110729x2_3 : Sum (page 110729) 64 7 3072 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110729x1_3 : Sum (page 110729) 32 39 (-3652) := join (a:=32) (n:=32) (m:=7) (z:=(-6724)) (w:=3072) p110729x1_2 p110729x2_3
private theorem p110729x0_3 : Sum (page 110729) 0 71 4617 := join (a:=0) (n:=32) (m:=39) (z:=8269) (w:=(-3652)) p110729x0_1 p110729x1_3
private theorem r110729 : Mixed 110729 110730 := rect_one (certify (K:=124) (blocks:=71) (s:=(-152)) (t:=4617) (by decide +kernel) s110729x0_1 p110729x0_3 (by decide +kernel))
private theorem g110729 : Mixed 110730 110731 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s110731x0_1 : Sum (candidate 110731) 1 124 (-146) := checked (by decide +kernel)
private theorem p110731x0_1 : Sum (page 110731) 0 32 8266 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110731x1_2 : Sum (page 110731) 32 32 (-6724) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110731x2_3 : Sum (page 110731) 64 7 3069 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110731x1_3 : Sum (page 110731) 32 39 (-3655) := join (a:=32) (n:=32) (m:=7) (z:=(-6724)) (w:=3069) p110731x1_2 p110731x2_3
private theorem p110731x0_3 : Sum (page 110731) 0 71 4611 := join (a:=0) (n:=32) (m:=39) (z:=8266) (w:=(-3655)) p110731x0_1 p110731x1_3
private theorem r110731 : Mixed 110731 110732 := rect_one (certify (K:=124) (blocks:=71) (s:=(-146)) (t:=4611) (by decide +kernel) s110731x0_1 p110731x0_3 (by decide +kernel))
private theorem g110731 : Mixed 110732 110749 := from_sparse (skip_interval (n:=17) (w:=0x40380812081d8084a04018081610028080604) (by decide +kernel))
private theorem s110749x0_1 : Sum (candidate 110749) 1 124 (-146) := checked (by decide +kernel)
private theorem p110749x0_1 : Sum (page 110749) 0 32 8295 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110749x1_2 : Sum (page 110749) 32 32 (-6766) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110749x2_3 : Sum (page 110749) 64 7 3082 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110749x1_3 : Sum (page 110749) 32 39 (-3684) := join (a:=32) (n:=32) (m:=7) (z:=(-6766)) (w:=3082) p110749x1_2 p110749x2_3
private theorem p110749x0_3 : Sum (page 110749) 0 71 4611 := join (a:=0) (n:=32) (m:=39) (z:=8295) (w:=(-3684)) p110749x0_1 p110749x1_3
private theorem r110749 : Mixed 110749 110750 := rect_one (certify (K:=124) (blocks:=71) (s:=(-146)) (t:=4611) (by decide +kernel) s110749x0_1 p110749x0_3 (by decide +kernel))
private theorem g110749 : Mixed 110750 110753 := from_sparse (skip_interval (n:=3) (w:=0x800602) (by decide +kernel))
private theorem s110753x0_1 : Sum (candidate 110753) 1 124 (-145) := checked (by decide +kernel)
private theorem p110753x0_1 : Sum (page 110753) 0 32 8295 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110753x1_2 : Sum (page 110753) 32 32 (-6768) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110753x2_3 : Sum (page 110753) 64 7 3083 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110753x1_3 : Sum (page 110753) 32 39 (-3685) := join (a:=32) (n:=32) (m:=7) (z:=(-6768)) (w:=3083) p110753x1_2 p110753x2_3
private theorem p110753x0_3 : Sum (page 110753) 0 71 4610 := join (a:=0) (n:=32) (m:=39) (z:=8295) (w:=(-3685)) p110753x0_1 p110753x1_3
private theorem r110753 : Mixed 110753 110754 := rect_one (certify (K:=124) (blocks:=71) (s:=(-145)) (t:=4610) (by decide +kernel) s110753x0_1 p110753x0_3 (by decide +kernel))
private theorem g110753 : Mixed 110754 110771 := from_sparse (skip_interval (n:=17) (w:=0x2018420202028101202038201602018100a02) (by decide +kernel))
private theorem s110771x0_1 : Sum (candidate 110771) 1 124 (-149) := checked (by decide +kernel)
private theorem p110771x0_1 : Sum (page 110771) 0 32 8280 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110771x1_2 : Sum (page 110771) 32 32 (-6746) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110771x2_3 : Sum (page 110771) 64 7 3080 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110771x1_3 : Sum (page 110771) 32 39 (-3666) := join (a:=32) (n:=32) (m:=7) (z:=(-6746)) (w:=3080) p110771x1_2 p110771x2_3
private theorem p110771x0_3 : Sum (page 110771) 0 71 4614 := join (a:=0) (n:=32) (m:=39) (z:=8280) (w:=(-3666)) p110771x0_1 p110771x1_3
private theorem r110771 : Mixed 110771 110772 := rect_one (certify (K:=124) (blocks:=71) (s:=(-149)) (t:=4614) (by decide +kernel) s110771x0_1 p110771x0_3 (by decide +kernel))
private theorem g110771 : Mixed 110772 110777 := from_sparse (skip_interval (n:=5) (w:=0x8018081a04) (by decide +kernel))
private theorem s110777x0_1 : Sum (candidate 110777) 1 124 (-146) := checked (by decide +kernel)
private theorem p110777x0_1 : Sum (page 110777) 0 32 8303 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110777x1_2 : Sum (page 110777) 32 32 (-6772) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110777x2_3 : Sum (page 110777) 64 7 3080 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110777x1_3 : Sum (page 110777) 32 39 (-3692) := join (a:=32) (n:=32) (m:=7) (z:=(-6772)) (w:=3080) p110777x1_2 p110777x2_3
private theorem p110777x0_3 : Sum (page 110777) 0 71 4611 := join (a:=0) (n:=32) (m:=39) (z:=8303) (w:=(-3692)) p110777x0_1 p110777x1_3
private theorem r110777 : Mixed 110777 110778 := rect_one (certify (K:=124) (blocks:=71) (s:=(-146)) (t:=4611) (by decide +kernel) s110777x0_1 p110777x0_3 (by decide +kernel))
private theorem g110777 : Mixed 110778 110807 := from_sparse (skip_interval (n:=29) (w:=0x2018100e02598401202328100a02018202e02a181006020290116020d8105e02) (by decide +kernel))
private theorem s110807x0_1 : Sum (candidate 110807) 1 124 (-154) := checked (by decide +kernel)
private theorem p110807x0_1 : Sum (page 110807) 0 32 8304 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110807x1_2 : Sum (page 110807) 32 32 (-6770) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110807x2_3 : Sum (page 110807) 64 7 3085 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110807x1_3 : Sum (page 110807) 32 39 (-3685) := join (a:=32) (n:=32) (m:=7) (z:=(-6770)) (w:=3085) p110807x1_2 p110807x2_3
private theorem p110807x0_3 : Sum (page 110807) 0 71 4619 := join (a:=0) (n:=32) (m:=39) (z:=8304) (w:=(-3685)) p110807x0_1 p110807x1_3
private theorem r110807 : Mixed 110807 110808 := rect_one (certify (K:=124) (blocks:=71) (s:=(-154)) (t:=4619) (by decide +kernel) s110807x0_1 p110807x0_3 (by decide +kernel))
private theorem g110807 : Mixed 110808 110813 := from_sparse (skip_interval (n:=5) (w:=0x4018083a08) (by decide +kernel))
private theorem s110813x0_1 : Sum (candidate 110813) 1 124 (-151) := checked (by decide +kernel)
private theorem p110813x0_1 : Sum (page 110813) 0 32 8316 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110813x1_2 : Sum (page 110813) 32 32 (-6785) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110813x2_3 : Sum (page 110813) 64 7 3085 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110813x1_3 : Sum (page 110813) 32 39 (-3700) := join (a:=32) (n:=32) (m:=7) (z:=(-6785)) (w:=3085) p110813x1_2 p110813x2_3
private theorem p110813x0_3 : Sum (page 110813) 0 71 4616 := join (a:=0) (n:=32) (m:=39) (z:=8316) (w:=(-3700)) p110813x0_1 p110813x1_3
private theorem r110813 : Mixed 110813 110814 := rect_one (certify (K:=124) (blocks:=71) (s:=(-151)) (t:=4616) (by decide +kernel) s110813x0_1 p110813x0_3 (by decide +kernel))
private theorem g110813 : Mixed 110814 110819 := from_sparse (skip_interval (n:=5) (w:=0x2048800a02) (by decide +kernel))
private theorem s110819x0_1 : Sum (candidate 110819) 1 124 (-176) := checked (by decide +kernel)
private theorem p110819x0_1 : Sum (page 110819) 0 32 8332 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110819x1_2 : Sum (page 110819) 32 32 (-6771) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110819x2_3 : Sum (page 110819) 64 7 3080 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110819x1_3 : Sum (page 110819) 32 39 (-3691) := join (a:=32) (n:=32) (m:=7) (z:=(-6771)) (w:=3080) p110819x1_2 p110819x2_3
private theorem p110819x0_3 : Sum (page 110819) 0 71 4641 := join (a:=0) (n:=32) (m:=39) (z:=8332) (w:=(-3691)) p110819x0_1 p110819x1_3
private theorem r110819 : Mixed 110819 110820 := rect_one (certify (K:=124) (blocks:=71) (s:=(-176)) (t:=4641) (by decide +kernel) s110819x0_1 p110819x0_3 (by decide +kernel))
private theorem g110819 : Mixed 110820 110821 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s110821x0_1 : Sum (candidate 110821) 1 124 (-177) := checked (by decide +kernel)
private theorem p110821x0_1 : Sum (page 110821) 0 32 8334 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110821x1_2 : Sum (page 110821) 32 32 (-6770) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110821x2_3 : Sum (page 110821) 64 7 3078 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110821x1_3 : Sum (page 110821) 32 39 (-3692) := join (a:=32) (n:=32) (m:=7) (z:=(-6770)) (w:=3078) p110821x1_2 p110821x2_3
private theorem p110821x0_3 : Sum (page 110821) 0 71 4642 := join (a:=0) (n:=32) (m:=39) (z:=8334) (w:=(-3692)) p110821x0_1 p110821x1_3
private theorem r110821 : Mixed 110821 110822 := rect_one (certify (K:=124) (blocks:=71) (s:=(-177)) (t:=4642) (by decide +kernel) s110821x0_1 p110821x0_3 (by decide +kernel))
private theorem g110821 : Mixed 110822 110849 := from_sparse (skip_interval (n:=27) (w:=0x4000602028118e02018221e020b8103602448400e020181266020c8200602) (by decide +kernel))
private theorem s110849x0_1 : Sum (candidate 110849) 1 124 (-189) := checked (by decide +kernel)
private theorem p110849x0_1 : Sum (page 110849) 0 32 8349 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110849x1_2 : Sum (page 110849) 32 32 (-6758) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110849x2_3 : Sum (page 110849) 64 7 3063 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110849x1_3 : Sum (page 110849) 32 39 (-3695) := join (a:=32) (n:=32) (m:=7) (z:=(-6758)) (w:=3063) p110849x1_2 p110849x2_3
private theorem p110849x0_3 : Sum (page 110849) 0 71 4654 := join (a:=0) (n:=32) (m:=39) (z:=8349) (w:=(-3695)) p110849x0_1 p110849x1_3
private theorem r110849 : Mixed 110849 110850 := rect_one (certify (K:=124) (blocks:=71) (s:=(-189)) (t:=4654) (by decide +kernel) s110849x0_1 p110849x0_3 (by decide +kernel))
private theorem g110849 : Mixed 110850 110863 := from_sparse (skip_interval (n:=13) (w:=0x21d8100602088200a02048101a02) (by decide +kernel))
private theorem s110863x0_1 : Sum (candidate 110863) 1 124 (-163) := checked (by decide +kernel)
private theorem p110863x0_1 : Sum (page 110863) 0 32 8328 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110863x1_2 : Sum (page 110863) 32 32 (-6765) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110863x2_3 : Sum (page 110863) 64 7 3065 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110863x1_3 : Sum (page 110863) 32 39 (-3700) := join (a:=32) (n:=32) (m:=7) (z:=(-6765)) (w:=3065) p110863x1_2 p110863x2_3
private theorem p110863x0_3 : Sum (page 110863) 0 71 4628 := join (a:=0) (n:=32) (m:=39) (z:=8328) (w:=(-3700)) p110863x0_1 p110863x1_3
private theorem r110863 : Mixed 110863 110864 := rect_one (certify (K:=124) (blocks:=71) (s:=(-163)) (t:=4628) (by decide +kernel) s110863x0_1 p110863x0_3 (by decide +kernel))
private theorem g110863 : Mixed 110864 110879 := from_sparse (skip_interval (n:=15) (w:=0x806043e8080e080480816040e8080610) (by decide +kernel))
private theorem s110879x0_1 : Sum (candidate 110879) 1 124 (-133) := checked (by decide +kernel)
private theorem p110879x0_1 : Sum (page 110879) 0 32 8287 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110879x1_2 : Sum (page 110879) 32 32 (-6756) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110879x2_3 : Sum (page 110879) 64 7 3067 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110879x1_3 : Sum (page 110879) 32 39 (-3689) := join (a:=32) (n:=32) (m:=7) (z:=(-6756)) (w:=3067) p110879x1_2 p110879x2_3
private theorem p110879x0_3 : Sum (page 110879) 0 71 4598 := join (a:=0) (n:=32) (m:=39) (z:=8287) (w:=(-3689)) p110879x0_1 p110879x1_3
private theorem r110879 : Mixed 110879 110880 := rect_one (certify (K:=124) (blocks:=71) (s:=(-133)) (t:=4598) (by decide +kernel) s110879x0_1 p110879x0_3 (by decide +kernel))
private theorem g110879 : Mixed 110880 110881 := from_sparse (skip_interval (n:=1) (w:=0x20) (by decide +kernel))
private theorem s110881x0_1 : Sum (candidate 110881) 1 124 (-125) := checked (by decide +kernel)
private theorem p110881x0_1 : Sum (page 110881) 0 32 8277 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110881x1_2 : Sum (page 110881) 32 32 (-6756) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110881x2_3 : Sum (page 110881) 64 7 3069 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110881x1_3 : Sum (page 110881) 32 39 (-3687) := join (a:=32) (n:=32) (m:=7) (z:=(-6756)) (w:=3069) p110881x1_2 p110881x2_3
private theorem p110881x0_3 : Sum (page 110881) 0 71 4590 := join (a:=0) (n:=32) (m:=39) (z:=8277) (w:=(-3687)) p110881x0_1 p110881x1_3
private theorem r110881 : Mixed 110881 110882 := rect_one (certify (K:=124) (blocks:=71) (s:=(-125)) (t:=4590) (by decide +kernel) s110881x0_1 p110881x0_3 (by decide +kernel))
private theorem g110881 : Mixed 110882 110899 := from_sparse (skip_interval (n:=17) (w:=0x2158400602568101602288206202028100602) (by decide +kernel))
private theorem s110899x0_1 : Sum (candidate 110899) 1 124 (-128) := checked (by decide +kernel)
private theorem p110899x0_1 : Sum (page 110899) 0 32 8281 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110899x1_2 : Sum (page 110899) 32 32 (-6752) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110899x2_3 : Sum (page 110899) 64 7 3064 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110899x1_3 : Sum (page 110899) 32 39 (-3688) := join (a:=32) (n:=32) (m:=7) (z:=(-6752)) (w:=3064) p110899x1_2 p110899x2_3
private theorem p110899x0_3 : Sum (page 110899) 0 71 4593 := join (a:=0) (n:=32) (m:=39) (z:=8281) (w:=(-3688)) p110899x0_1 p110899x1_3
private theorem r110899 : Mixed 110899 110900 := rect_one (certify (K:=124) (blocks:=71) (s:=(-128)) (t:=4593) (by decide +kernel) s110899x0_1 p110899x0_3 (by decide +kernel))
private theorem g110899 : Mixed 110900 110909 := from_sparse (skip_interval (n:=9) (w:=0x4048080a08068080604) (by decide +kernel))
private theorem s110909x0_1 : Sum (candidate 110909) 1 124 (-132) := checked (by decide +kernel)
private theorem p110909x0_1 : Sum (page 110909) 0 32 8281 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110909x1_2 : Sum (page 110909) 32 32 (-6744) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110909x2_3 : Sum (page 110909) 64 7 3060 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110909x1_3 : Sum (page 110909) 32 39 (-3684) := join (a:=32) (n:=32) (m:=7) (z:=(-6744)) (w:=3060) p110909x1_2 p110909x2_3
private theorem p110909x0_3 : Sum (page 110909) 0 71 4597 := join (a:=0) (n:=32) (m:=39) (z:=8281) (w:=(-3684)) p110909x0_1 p110909x1_3
private theorem r110909 : Mixed 110909 110910 := rect_one (certify (K:=124) (blocks:=71) (s:=(-132)) (t:=4597) (by decide +kernel) s110909x0_1 p110909x0_3 (by decide +kernel))
private theorem g110909 : Mixed 110910 110917 := from_sparse (skip_interval (n:=7) (w:=0x100a02019018a02) (by decide +kernel))
private theorem s110917x0_1 : Sum (candidate 110917) 1 124 (-154) := checked (by decide +kernel)
private theorem p110917x0_1 : Sum (page 110917) 0 32 8305 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110917x1_2 : Sum (page 110917) 32 32 (-6749) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110917x2_3 : Sum (page 110917) 64 7 3063 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110917x1_3 : Sum (page 110917) 32 39 (-3686) := join (a:=32) (n:=32) (m:=7) (z:=(-6749)) (w:=3063) p110917x1_2 p110917x2_3
private theorem p110917x0_3 : Sum (page 110917) 0 71 4619 := join (a:=0) (n:=32) (m:=39) (z:=8305) (w:=(-3686)) p110917x0_1 p110917x1_3
private theorem r110917 : Mixed 110917 110918 := rect_one (certify (K:=124) (blocks:=71) (s:=(-154)) (t:=4619) (by decide +kernel) s110917x0_1 p110917x0_3 (by decide +kernel))
private theorem g110917 : Mixed 110918 110921 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s110921x0_1 : Sum (candidate 110921) 1 124 (-150) := checked (by decide +kernel)
private theorem p110921x0_1 : Sum (page 110921) 0 32 8298 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110921x1_2 : Sum (page 110921) 32 32 (-6744) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110921x2_3 : Sum (page 110921) 64 7 3061 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110921x1_3 : Sum (page 110921) 32 39 (-3683) := join (a:=32) (n:=32) (m:=7) (z:=(-6744)) (w:=3061) p110921x1_2 p110921x2_3
private theorem p110921x0_3 : Sum (page 110921) 0 71 4615 := join (a:=0) (n:=32) (m:=39) (z:=8298) (w:=(-3683)) p110921x0_1 p110921x1_3
private theorem r110921 : Mixed 110921 110922 := rect_one (certify (K:=124) (blocks:=71) (s:=(-150)) (t:=4615) (by decide +kernel) s110921x0_1 p110921x0_3 (by decide +kernel))
private theorem g110921 : Mixed 110922 110923 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s110923x0_1 : Sum (candidate 110923) 1 123 (-180) := checked (by decide +kernel)
private theorem p110923x0_1 : Sum (page 110923) 0 32 8292 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110923x1_2 : Sum (page 110923) 32 32 (-6745) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110923x2_3 : Sum (page 110923) 64 7 3062 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110923x1_3 : Sum (page 110923) 32 39 (-3683) := join (a:=32) (n:=32) (m:=7) (z:=(-6745)) (w:=3062) p110923x1_2 p110923x2_3
private theorem p110923x0_3 : Sum (page 110923) 0 71 4609 := join (a:=0) (n:=32) (m:=39) (z:=8292) (w:=(-3683)) p110923x0_1 p110923x1_3
private theorem r110923 : Mixed 110923 110924 := rect_one (certify (K:=123) (blocks:=71) (s:=(-180)) (t:=4609) (by decide +kernel) s110923x0_1 p110923x0_3 (by decide +kernel))
private theorem g110923 : Mixed 110924 110927 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s110927x0_1 : Sum (candidate 110927) 1 123 (-166) := checked (by decide +kernel)
private theorem p110927x0_1 : Sum (page 110927) 0 32 8286 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110927x1_2 : Sum (page 110927) 32 32 (-6752) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110927x2_3 : Sum (page 110927) 64 7 3061 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110927x1_3 : Sum (page 110927) 32 39 (-3691) := join (a:=32) (n:=32) (m:=7) (z:=(-6752)) (w:=3061) p110927x1_2 p110927x2_3
private theorem p110927x0_3 : Sum (page 110927) 0 71 4595 := join (a:=0) (n:=32) (m:=39) (z:=8286) (w:=(-3691)) p110927x0_1 p110927x1_3
private theorem r110927 : Mixed 110927 110928 := rect_one (certify (K:=123) (blocks:=71) (s:=(-166)) (t:=4595) (by decide +kernel) s110927x0_1 p110927x0_3 (by decide +kernel))
private theorem g110927 : Mixed 110928 110933 := from_sparse (skip_interval (n:=5) (w:=0x4018080e10) (by decide +kernel))
private theorem s110933x0_1 : Sum (candidate 110933) 1 123 (-186) := checked (by decide +kernel)
private theorem p110933x0_1 : Sum (page 110933) 0 32 8300 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110933x1_2 : Sum (page 110933) 32 32 (-6746) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110933x2_3 : Sum (page 110933) 64 7 3061 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110933x1_3 : Sum (page 110933) 32 39 (-3685) := join (a:=32) (n:=32) (m:=7) (z:=(-6746)) (w:=3061) p110933x1_2 p110933x2_3
private theorem p110933x0_3 : Sum (page 110933) 0 71 4615 := join (a:=0) (n:=32) (m:=39) (z:=8300) (w:=(-3685)) p110933x0_1 p110933x1_3
private theorem r110933 : Mixed 110933 110934 := rect_one (certify (K:=123) (blocks:=71) (s:=(-186)) (t:=4615) (by decide +kernel) s110933x0_1 p110933x0_3 (by decide +kernel))
private theorem g110933 : Mixed 110934 110939 := from_sparse (skip_interval (n:=5) (w:=0x2018200a02) (by decide +kernel))
private theorem s110939x0_1 : Sum (candidate 110939) 1 123 (-185) := checked (by decide +kernel)
private theorem p110939x0_1 : Sum (page 110939) 0 32 8283 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110939x1_2 : Sum (page 110939) 32 32 (-6731) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110939x2_3 : Sum (page 110939) 64 7 3062 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110939x1_3 : Sum (page 110939) 32 39 (-3669) := join (a:=32) (n:=32) (m:=7) (z:=(-6731)) (w:=3062) p110939x1_2 p110939x2_3
private theorem p110939x0_3 : Sum (page 110939) 0 71 4614 := join (a:=0) (n:=32) (m:=39) (z:=8283) (w:=(-3669)) p110939x0_1 p110939x1_3
private theorem r110939 : Mixed 110939 110940 := rect_one (certify (K:=123) (blocks:=71) (s:=(-185)) (t:=4614) (by decide +kernel) s110939x0_1 p110939x0_3 (by decide +kernel))
private theorem g110939 : Mixed 110940 110947 := from_sparse (skip_interval (n:=7) (w:=0x80a200d8082604) (by decide +kernel))
private theorem s110947x0_1 : Sum (candidate 110947) 1 123 (-206) := checked (by decide +kernel)
private theorem p110947x0_1 : Sum (page 110947) 0 32 8293 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110947x1_2 : Sum (page 110947) 32 32 (-6706) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110947x2_3 : Sum (page 110947) 64 7 3048 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110947x1_3 : Sum (page 110947) 32 39 (-3658) := join (a:=32) (n:=32) (m:=7) (z:=(-6706)) (w:=3048) p110947x1_2 p110947x2_3
private theorem p110947x0_3 : Sum (page 110947) 0 71 4635 := join (a:=0) (n:=32) (m:=39) (z:=8293) (w:=(-3658)) p110947x0_1 p110947x1_3
private theorem r110947 : Mixed 110947 110948 := rect_one (certify (K:=123) (blocks:=71) (s:=(-206)) (t:=4635) (by decide +kernel) s110947x0_1 p110947x0_3 (by decide +kernel))
private theorem g110947 : Mixed 110948 110951 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s110951x0_1 : Sum (candidate 110951) 1 123 (-216) := checked (by decide +kernel)
private theorem p110951x0_1 : Sum (page 110951) 0 32 8316 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110951x1_2 : Sum (page 110951) 32 32 (-6724) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110951x2_3 : Sum (page 110951) 64 7 3053 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110951x1_3 : Sum (page 110951) 32 39 (-3671) := join (a:=32) (n:=32) (m:=7) (z:=(-6724)) (w:=3053) p110951x1_2 p110951x2_3
private theorem p110951x0_3 : Sum (page 110951) 0 71 4645 := join (a:=0) (n:=32) (m:=39) (z:=8316) (w:=(-3671)) p110951x0_1 p110951x1_3
private theorem r110951 : Mixed 110951 110952 := rect_one (certify (K:=123) (blocks:=71) (s:=(-216)) (t:=4645) (by decide +kernel) s110951x0_1 p110951x0_3 (by decide +kernel))
private theorem g110951 : Mixed 110952 110969 := from_sparse (skip_interval (n:=17) (w:=0x8018080a04128081210088080e04018096a08) (by decide +kernel))
private theorem s110969x0_1 : Sum (candidate 110969) 1 123 (-217) := checked (by decide +kernel)
private theorem p110969x0_1 : Sum (page 110969) 0 32 8306 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110969x1_2 : Sum (page 110969) 32 32 (-6708) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110969x2_3 : Sum (page 110969) 64 7 3048 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110969x1_3 : Sum (page 110969) 32 39 (-3660) := join (a:=32) (n:=32) (m:=7) (z:=(-6708)) (w:=3048) p110969x1_2 p110969x2_3
private theorem p110969x0_3 : Sum (page 110969) 0 71 4646 := join (a:=0) (n:=32) (m:=39) (z:=8306) (w:=(-3660)) p110969x0_1 p110969x1_3
private theorem r110969 : Mixed 110969 110970 := rect_one (certify (K:=123) (blocks:=71) (s:=(-217)) (t:=4646) (by decide +kernel) s110969x0_1 p110969x0_3 (by decide +kernel))
private theorem g110969 : Mixed 110970 110977 := from_sparse (skip_interval (n:=7) (w:=0x2003202018100e02) (by decide +kernel))
private theorem s110977x0_1 : Sum (candidate 110977) 1 123 (-226) := checked (by decide +kernel)
private theorem p110977x0_1 : Sum (page 110977) 0 32 8287 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110977x1_2 : Sum (page 110977) 32 32 (-6694) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110977x2_3 : Sum (page 110977) 64 7 3062 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110977x1_3 : Sum (page 110977) 32 39 (-3632) := join (a:=32) (n:=32) (m:=7) (z:=(-6694)) (w:=3062) p110977x1_2 p110977x2_3
private theorem p110977x0_3 : Sum (page 110977) 0 71 4655 := join (a:=0) (n:=32) (m:=39) (z:=8287) (w:=(-3632)) p110977x0_1 p110977x1_3
private theorem r110977 : Mixed 110977 110978 := rect_one (certify (K:=123) (blocks:=71) (s:=(-226)) (t:=4655) (by decide +kernel) s110977x0_1 p110977x0_3 (by decide +kernel))
private theorem g110977 : Mixed 110978 110989 := from_sparse (skip_interval (n:=11) (w:=0x105202018203a02068101202) (by decide +kernel))
private theorem s110989x0_1 : Sum (candidate 110989) 1 123 (-219) := checked (by decide +kernel)
private theorem p110989x0_1 : Sum (page 110989) 0 32 8279 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110989x1_2 : Sum (page 110989) 32 32 (-6696) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110989x2_3 : Sum (page 110989) 64 7 3065 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p110989x1_3 : Sum (page 110989) 32 39 (-3631) := join (a:=32) (n:=32) (m:=7) (z:=(-6696)) (w:=3065) p110989x1_2 p110989x2_3
private theorem p110989x0_3 : Sum (page 110989) 0 71 4648 := join (a:=0) (n:=32) (m:=39) (z:=8279) (w:=(-3631)) p110989x0_1 p110989x1_3
private theorem r110989 : Mixed 110989 110990 := rect_one (certify (K:=123) (blocks:=71) (s:=(-219)) (t:=4648) (by decide +kernel) s110989x0_1 p110989x0_3 (by decide +kernel))
private theorem g110989 : Mixed 110990 111029 := from_sparse (skip_interval (n:=39) (w:=0x1006020c8401602018108602098201202038103e02018801a02028100602058200e020d8100a02088400602) (by decide +kernel))
private theorem s111029x0_1 : Sum (candidate 111029) 1 123 (-259) := checked (by decide +kernel)
private theorem p111029x0_1 : Sum (page 111029) 0 32 8275 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111029x1_2 : Sum (page 111029) 32 32 (-6644) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111029x2_3 : Sum (page 111029) 64 7 3057 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111029x1_3 : Sum (page 111029) 32 39 (-3587) := join (a:=32) (n:=32) (m:=7) (z:=(-6644)) (w:=3057) p111029x1_2 p111029x2_3
private theorem p111029x0_3 : Sum (page 111029) 0 71 4688 := join (a:=0) (n:=32) (m:=39) (z:=8275) (w:=(-3587)) p111029x0_1 p111029x1_3
private theorem r111029 : Mixed 111029 111030 := rect_one (certify (K:=123) (blocks:=71) (s:=(-259)) (t:=4688) (by decide +kernel) s111029x0_1 p111029x0_3 (by decide +kernel))
private theorem g111029 : Mixed 111030 111031 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s111031x0_1 : Sum (candidate 111031) 1 123 (-264) := checked (by decide +kernel)
private theorem p111031x0_1 : Sum (page 111031) 0 32 8278 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111031x1_2 : Sum (page 111031) 32 32 (-6645) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111031x2_3 : Sum (page 111031) 64 7 3060 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111031x1_3 : Sum (page 111031) 32 39 (-3585) := join (a:=32) (n:=32) (m:=7) (z:=(-6645)) (w:=3060) p111031x1_2 p111031x2_3
private theorem p111031x0_3 : Sum (page 111031) 0 71 4693 := join (a:=0) (n:=32) (m:=39) (z:=8278) (w:=(-3585)) p111031x0_1 p111031x1_3
private theorem r111031 : Mixed 111031 111032 := rect_one (certify (K:=123) (blocks:=71) (s:=(-264)) (t:=4693) (by decide +kernel) s111031x0_1 p111031x0_3 (by decide +kernel))
private theorem g111031 : Mixed 111032 111043 := from_sparse (skip_interval (n:=11) (w:=0x80e40018084a04028081208) (by decide +kernel))
private theorem s111043x0_1 : Sum (candidate 111043) 1 123 (-282) := checked (by decide +kernel)
private theorem p111043x0_1 : Sum (page 111043) 0 32 8288 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111043x1_2 : Sum (page 111043) 32 32 (-6639) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111043x2_3 : Sum (page 111043) 64 7 3062 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111043x1_3 : Sum (page 111043) 32 39 (-3577) := join (a:=32) (n:=32) (m:=7) (z:=(-6639)) (w:=3062) p111043x1_2 p111043x2_3
private theorem p111043x0_3 : Sum (page 111043) 0 71 4711 := join (a:=0) (n:=32) (m:=39) (z:=8288) (w:=(-3577)) p111043x0_1 p111043x1_3
private theorem r111043 : Mixed 111043 111044 := rect_one (certify (K:=123) (blocks:=71) (s:=(-282)) (t:=4711) (by decide +kernel) s111043x0_1 p111043x0_3 (by decide +kernel))
private theorem g111043 : Mixed 111044 111049 := from_sparse (skip_interval (n:=5) (w:=0x8928080604) (by decide +kernel))
private theorem s111049x0_1 : Sum (candidate 111049) 1 123 (-280) := checked (by decide +kernel)
private theorem p111049x0_1 : Sum (page 111049) 0 32 8293 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111049x1_2 : Sum (page 111049) 32 32 (-6641) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111049x2_3 : Sum (page 111049) 64 7 3057 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111049x1_3 : Sum (page 111049) 32 39 (-3584) := join (a:=32) (n:=32) (m:=7) (z:=(-6641)) (w:=3057) p111049x1_2 p111049x2_3
private theorem p111049x0_3 : Sum (page 111049) 0 71 4709 := join (a:=0) (n:=32) (m:=39) (z:=8293) (w:=(-3584)) p111049x0_1 p111049x1_3
private theorem r111049 : Mixed 111049 111050 := rect_one (certify (K:=123) (blocks:=71) (s:=(-280)) (t:=4709) (by decide +kernel) s111049x0_1 p111049x0_3 (by decide +kernel))
private theorem g111049 : Mixed 111050 111053 := from_sparse (skip_interval (n:=3) (w:=0x11e602) (by decide +kernel))
private theorem s111053x0_1 : Sum (candidate 111053) 1 123 (-285) := checked (by decide +kernel)
private theorem p111053x0_1 : Sum (page 111053) 0 32 8279 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111053x1_2 : Sum (page 111053) 32 32 (-6631) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111053x2_3 : Sum (page 111053) 64 7 3066 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111053x1_3 : Sum (page 111053) 32 39 (-3565) := join (a:=32) (n:=32) (m:=7) (z:=(-6631)) (w:=3066) p111053x1_2 p111053x2_3
private theorem p111053x0_3 : Sum (page 111053) 0 71 4714 := join (a:=0) (n:=32) (m:=39) (z:=8279) (w:=(-3565)) p111053x0_1 p111053x1_3
private theorem r111053 : Mixed 111053 111054 := rect_one (certify (K:=123) (blocks:=71) (s:=(-285)) (t:=4714) (by decide +kernel) s111053x0_1 p111053x0_3 (by decide +kernel))
private theorem g111053 : Mixed 111054 111091 := from_sparse (skip_interval (n:=37) (w:=0x205840120202810620201820e2028a81006020f880da02048101602028200602088101a02018400a02) (by decide +kernel))
private theorem s111091x0_1 : Sum (candidate 111091) 1 123 (-337) := checked (by decide +kernel)
private theorem p111091x0_1 : Sum (page 111091) 0 32 8296 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111091x1_2 : Sum (page 111091) 32 32 (-6587) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111091x2_3 : Sum (page 111091) 64 7 3057 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111091x1_3 : Sum (page 111091) 32 39 (-3530) := join (a:=32) (n:=32) (m:=7) (z:=(-6587)) (w:=3057) p111091x1_2 p111091x2_3
private theorem p111091x0_3 : Sum (page 111091) 0 71 4766 := join (a:=0) (n:=32) (m:=39) (z:=8296) (w:=(-3530)) p111091x0_1 p111091x1_3
private theorem r111091 : Mixed 111091 111092 := rect_one (certify (K:=123) (blocks:=71) (s:=(-337)) (t:=4766) (by decide +kernel) s111091x0_1 p111091x0_3 (by decide +kernel))
private theorem g111091 : Mixed 111092 111103 := from_sparse (skip_interval (n:=11) (w:=0x9e204018080e08028080604) (by decide +kernel))
private theorem s111103x0_1 : Sum (candidate 111103) 1 123 (-302) := checked (by decide +kernel)
private theorem p111103x0_1 : Sum (page 111103) 0 32 8279 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111103x1_2 : Sum (page 111103) 32 32 (-6602) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111103x2_3 : Sum (page 111103) 64 7 3054 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111103x1_3 : Sum (page 111103) 32 39 (-3548) := join (a:=32) (n:=32) (m:=7) (z:=(-6602)) (w:=3054) p111103x1_2 p111103x2_3
private theorem p111103x0_3 : Sum (page 111103) 0 71 4731 := join (a:=0) (n:=32) (m:=39) (z:=8279) (w:=(-3548)) p111103x0_1 p111103x1_3
private theorem r111103 : Mixed 111103 111104 := rect_one (certify (K:=123) (blocks:=71) (s:=(-302)) (t:=4731) (by decide +kernel) s111103x0_1 p111103x0_3 (by decide +kernel))
private theorem g111103 : Mixed 111104 111109 := from_sparse (skip_interval (n:=5) (w:=0x44480836d9) (by decide +kernel))
private theorem s111109x0_1 : Sum (candidate 111109) 1 123 (-308) := checked (by decide +kernel)
private theorem p111109x0_1 : Sum (page 111109) 0 32 8291 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111109x1_2 : Sum (page 111109) 32 32 (-6607) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111109x2_3 : Sum (page 111109) 64 7 3053 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111109x1_3 : Sum (page 111109) 32 39 (-3554) := join (a:=32) (n:=32) (m:=7) (z:=(-6607)) (w:=3053) p111109x1_2 p111109x2_3
private theorem p111109x0_3 : Sum (page 111109) 0 71 4737 := join (a:=0) (n:=32) (m:=39) (z:=8291) (w:=(-3554)) p111109x0_1 p111109x1_3
private theorem r111109 : Mixed 111109 111110 := rect_one (certify (K:=123) (blocks:=71) (s:=(-308)) (t:=4737) (by decide +kernel) s111109x0_1 p111109x0_3 (by decide +kernel))
private theorem g111109 : Mixed 111110 111119 := from_sparse (skip_interval (n:=9) (w:=0x2018100a020b8200602) (by decide +kernel))
private theorem s111119x0_1 : Sum (candidate 111119) 1 123 (-327) := checked (by decide +kernel)
private theorem p111119x0_1 : Sum (page 111119) 0 32 8278 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111119x1_2 : Sum (page 111119) 32 32 (-6576) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111119x2_3 : Sum (page 111119) 64 7 3054 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111119x1_3 : Sum (page 111119) 32 39 (-3522) := join (a:=32) (n:=32) (m:=7) (z:=(-6576)) (w:=3054) p111119x1_2 p111119x2_3
private theorem p111119x0_3 : Sum (page 111119) 0 71 4756 := join (a:=0) (n:=32) (m:=39) (z:=8278) (w:=(-3522)) p111119x0_1 p111119x1_3
private theorem r111119 : Mixed 111119 111120 := rect_one (certify (K:=123) (blocks:=71) (s:=(-327)) (t:=4756) (by decide +kernel) s111119x0_1 p111119x0_3 (by decide +kernel))
private theorem g111119 : Mixed 111120 111121 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem h0_1 : Mixed 110581 110582 := r110581
private theorem h1_2 : Mixed 110582 110587 := g110581
private theorem h2_3 : Mixed 110587 110588 := r110587
private theorem h1_3 : Mixed 110582 110588 := mixed_join (b:=110587) h1_2 h2_3
private theorem h0_3 : Mixed 110581 110588 := mixed_join (b:=110582) h0_1 h1_3
private theorem h3_4 : Mixed 110588 110597 := g110587
private theorem h4_5 : Mixed 110597 110598 := r110597
private theorem h5_6 : Mixed 110598 110603 := g110597
private theorem h4_6 : Mixed 110597 110603 := mixed_join (b:=110598) h4_5 h5_6
private theorem h3_6 : Mixed 110588 110603 := mixed_join (b:=110597) h3_4 h4_6
private theorem h0_6 : Mixed 110581 110603 := mixed_join (b:=110588) h0_3 h3_6
private theorem h6_7 : Mixed 110603 110604 := r110603
private theorem h7_8 : Mixed 110604 110609 := g110603
private theorem h8_9 : Mixed 110609 110610 := r110609
private theorem h7_9 : Mixed 110604 110610 := mixed_join (b:=110609) h7_8 h8_9
private theorem h6_9 : Mixed 110603 110610 := mixed_join (b:=110604) h6_7 h7_9
private theorem h9_10 : Mixed 110610 110623 := g110609
private theorem h10_11 : Mixed 110623 110624 := r110623
private theorem h11_12 : Mixed 110624 110629 := g110623
private theorem h10_12 : Mixed 110623 110629 := mixed_join (b:=110624) h10_11 h11_12
private theorem h9_12 : Mixed 110610 110629 := mixed_join (b:=110623) h9_10 h10_12
private theorem h6_12 : Mixed 110603 110629 := mixed_join (b:=110610) h6_9 h9_12
private theorem h0_12 : Mixed 110581 110629 := mixed_join (b:=110603) h0_6 h6_12
private theorem h12_13 : Mixed 110629 110630 := r110629
private theorem h13_14 : Mixed 110630 110641 := g110629
private theorem h14_15 : Mixed 110641 110642 := r110641
private theorem h13_15 : Mixed 110630 110642 := mixed_join (b:=110641) h13_14 h14_15
private theorem h12_15 : Mixed 110629 110642 := mixed_join (b:=110630) h12_13 h13_15
private theorem h15_16 : Mixed 110642 110647 := g110641
private theorem h16_17 : Mixed 110647 110648 := r110647
private theorem h17_18 : Mixed 110648 110651 := g110647
private theorem h16_18 : Mixed 110647 110651 := mixed_join (b:=110648) h16_17 h17_18
private theorem h15_18 : Mixed 110642 110651 := mixed_join (b:=110647) h15_16 h16_18
private theorem h12_18 : Mixed 110629 110651 := mixed_join (b:=110642) h12_15 h15_18
private theorem h18_19 : Mixed 110651 110652 := r110651
private theorem h19_20 : Mixed 110652 110681 := g110651
private theorem h20_21 : Mixed 110681 110682 := r110681
private theorem h19_21 : Mixed 110652 110682 := mixed_join (b:=110681) h19_20 h20_21
private theorem h18_21 : Mixed 110651 110682 := mixed_join (b:=110652) h18_19 h19_21
private theorem h21_22 : Mixed 110682 110711 := g110681
private theorem h22_23 : Mixed 110711 110712 := r110711
private theorem h23_24 : Mixed 110712 110729 := g110711
private theorem h22_24 : Mixed 110711 110729 := mixed_join (b:=110712) h22_23 h23_24
private theorem h21_24 : Mixed 110682 110729 := mixed_join (b:=110711) h21_22 h22_24
private theorem h18_24 : Mixed 110651 110729 := mixed_join (b:=110682) h18_21 h21_24
private theorem h12_24 : Mixed 110629 110729 := mixed_join (b:=110651) h12_18 h18_24
private theorem h0_24 : Mixed 110581 110729 := mixed_join (b:=110629) h0_12 h12_24
private theorem h24_25 : Mixed 110729 110730 := r110729
private theorem h25_26 : Mixed 110730 110731 := g110729
private theorem h26_27 : Mixed 110731 110732 := r110731
private theorem h25_27 : Mixed 110730 110732 := mixed_join (b:=110731) h25_26 h26_27
private theorem h24_27 : Mixed 110729 110732 := mixed_join (b:=110730) h24_25 h25_27
private theorem h27_28 : Mixed 110732 110749 := g110731
private theorem h28_29 : Mixed 110749 110750 := r110749
private theorem h29_30 : Mixed 110750 110753 := g110749
private theorem h28_30 : Mixed 110749 110753 := mixed_join (b:=110750) h28_29 h29_30
private theorem h27_30 : Mixed 110732 110753 := mixed_join (b:=110749) h27_28 h28_30
private theorem h24_30 : Mixed 110729 110753 := mixed_join (b:=110732) h24_27 h27_30
private theorem h30_31 : Mixed 110753 110754 := r110753
private theorem h31_32 : Mixed 110754 110771 := g110753
private theorem h32_33 : Mixed 110771 110772 := r110771
private theorem h31_33 : Mixed 110754 110772 := mixed_join (b:=110771) h31_32 h32_33
private theorem h30_33 : Mixed 110753 110772 := mixed_join (b:=110754) h30_31 h31_33
private theorem h33_34 : Mixed 110772 110777 := g110771
private theorem h34_35 : Mixed 110777 110778 := r110777
private theorem h35_36 : Mixed 110778 110807 := g110777
private theorem h34_36 : Mixed 110777 110807 := mixed_join (b:=110778) h34_35 h35_36
private theorem h33_36 : Mixed 110772 110807 := mixed_join (b:=110777) h33_34 h34_36
private theorem h30_36 : Mixed 110753 110807 := mixed_join (b:=110772) h30_33 h33_36
private theorem h24_36 : Mixed 110729 110807 := mixed_join (b:=110753) h24_30 h30_36
private theorem h36_37 : Mixed 110807 110808 := r110807
private theorem h37_38 : Mixed 110808 110813 := g110807
private theorem h38_39 : Mixed 110813 110814 := r110813
private theorem h37_39 : Mixed 110808 110814 := mixed_join (b:=110813) h37_38 h38_39
private theorem h36_39 : Mixed 110807 110814 := mixed_join (b:=110808) h36_37 h37_39
private theorem h39_40 : Mixed 110814 110819 := g110813
private theorem h40_41 : Mixed 110819 110820 := r110819
private theorem h41_42 : Mixed 110820 110821 := g110819
private theorem h40_42 : Mixed 110819 110821 := mixed_join (b:=110820) h40_41 h41_42
private theorem h39_42 : Mixed 110814 110821 := mixed_join (b:=110819) h39_40 h40_42
private theorem h36_42 : Mixed 110807 110821 := mixed_join (b:=110814) h36_39 h39_42
private theorem h42_43 : Mixed 110821 110822 := r110821
private theorem h43_44 : Mixed 110822 110849 := g110821
private theorem h44_45 : Mixed 110849 110850 := r110849
private theorem h43_45 : Mixed 110822 110850 := mixed_join (b:=110849) h43_44 h44_45
private theorem h42_45 : Mixed 110821 110850 := mixed_join (b:=110822) h42_43 h43_45
private theorem h45_46 : Mixed 110850 110863 := g110849
private theorem h46_47 : Mixed 110863 110864 := r110863
private theorem h47_48 : Mixed 110864 110879 := g110863
private theorem h46_48 : Mixed 110863 110879 := mixed_join (b:=110864) h46_47 h47_48
private theorem h45_48 : Mixed 110850 110879 := mixed_join (b:=110863) h45_46 h46_48
private theorem h42_48 : Mixed 110821 110879 := mixed_join (b:=110850) h42_45 h45_48
private theorem h36_48 : Mixed 110807 110879 := mixed_join (b:=110821) h36_42 h42_48
private theorem h24_48 : Mixed 110729 110879 := mixed_join (b:=110807) h24_36 h36_48
private theorem h0_48 : Mixed 110581 110879 := mixed_join (b:=110729) h0_24 h24_48
private theorem h48_49 : Mixed 110879 110880 := r110879
private theorem h49_50 : Mixed 110880 110881 := g110879
private theorem h50_51 : Mixed 110881 110882 := r110881
private theorem h49_51 : Mixed 110880 110882 := mixed_join (b:=110881) h49_50 h50_51
private theorem h48_51 : Mixed 110879 110882 := mixed_join (b:=110880) h48_49 h49_51
private theorem h51_52 : Mixed 110882 110899 := g110881
private theorem h52_53 : Mixed 110899 110900 := r110899
private theorem h53_54 : Mixed 110900 110909 := g110899
private theorem h52_54 : Mixed 110899 110909 := mixed_join (b:=110900) h52_53 h53_54
private theorem h51_54 : Mixed 110882 110909 := mixed_join (b:=110899) h51_52 h52_54
private theorem h48_54 : Mixed 110879 110909 := mixed_join (b:=110882) h48_51 h51_54
private theorem h54_55 : Mixed 110909 110910 := r110909
private theorem h55_56 : Mixed 110910 110917 := g110909
private theorem h56_57 : Mixed 110917 110918 := r110917
private theorem h55_57 : Mixed 110910 110918 := mixed_join (b:=110917) h55_56 h56_57
private theorem h54_57 : Mixed 110909 110918 := mixed_join (b:=110910) h54_55 h55_57
private theorem h57_58 : Mixed 110918 110921 := g110917
private theorem h58_59 : Mixed 110921 110922 := r110921
private theorem h59_60 : Mixed 110922 110923 := g110921
private theorem h58_60 : Mixed 110921 110923 := mixed_join (b:=110922) h58_59 h59_60
private theorem h57_60 : Mixed 110918 110923 := mixed_join (b:=110921) h57_58 h58_60
private theorem h54_60 : Mixed 110909 110923 := mixed_join (b:=110918) h54_57 h57_60
private theorem h48_60 : Mixed 110879 110923 := mixed_join (b:=110909) h48_54 h54_60
private theorem h60_61 : Mixed 110923 110924 := r110923
private theorem h61_62 : Mixed 110924 110927 := g110923
private theorem h62_63 : Mixed 110927 110928 := r110927
private theorem h61_63 : Mixed 110924 110928 := mixed_join (b:=110927) h61_62 h62_63
private theorem h60_63 : Mixed 110923 110928 := mixed_join (b:=110924) h60_61 h61_63
private theorem h63_64 : Mixed 110928 110933 := g110927
private theorem h64_65 : Mixed 110933 110934 := r110933
private theorem h65_66 : Mixed 110934 110939 := g110933
private theorem h64_66 : Mixed 110933 110939 := mixed_join (b:=110934) h64_65 h65_66
private theorem h63_66 : Mixed 110928 110939 := mixed_join (b:=110933) h63_64 h64_66
private theorem h60_66 : Mixed 110923 110939 := mixed_join (b:=110928) h60_63 h63_66
private theorem h66_67 : Mixed 110939 110940 := r110939
private theorem h67_68 : Mixed 110940 110947 := g110939
private theorem h68_69 : Mixed 110947 110948 := r110947
private theorem h67_69 : Mixed 110940 110948 := mixed_join (b:=110947) h67_68 h68_69
private theorem h66_69 : Mixed 110939 110948 := mixed_join (b:=110940) h66_67 h67_69
private theorem h69_70 : Mixed 110948 110951 := g110947
private theorem h70_71 : Mixed 110951 110952 := r110951
private theorem h71_72 : Mixed 110952 110969 := g110951
private theorem h70_72 : Mixed 110951 110969 := mixed_join (b:=110952) h70_71 h71_72
private theorem h69_72 : Mixed 110948 110969 := mixed_join (b:=110951) h69_70 h70_72
private theorem h66_72 : Mixed 110939 110969 := mixed_join (b:=110948) h66_69 h69_72
private theorem h60_72 : Mixed 110923 110969 := mixed_join (b:=110939) h60_66 h66_72
private theorem h48_72 : Mixed 110879 110969 := mixed_join (b:=110923) h48_60 h60_72
private theorem h72_73 : Mixed 110969 110970 := r110969
private theorem h73_74 : Mixed 110970 110977 := g110969
private theorem h74_75 : Mixed 110977 110978 := r110977
private theorem h73_75 : Mixed 110970 110978 := mixed_join (b:=110977) h73_74 h74_75
private theorem h72_75 : Mixed 110969 110978 := mixed_join (b:=110970) h72_73 h73_75
private theorem h75_76 : Mixed 110978 110989 := g110977
private theorem h76_77 : Mixed 110989 110990 := r110989
private theorem h77_78 : Mixed 110990 111029 := g110989
private theorem h76_78 : Mixed 110989 111029 := mixed_join (b:=110990) h76_77 h77_78
private theorem h75_78 : Mixed 110978 111029 := mixed_join (b:=110989) h75_76 h76_78
private theorem h72_78 : Mixed 110969 111029 := mixed_join (b:=110978) h72_75 h75_78
private theorem h78_79 : Mixed 111029 111030 := r111029
private theorem h79_80 : Mixed 111030 111031 := g111029
private theorem h80_81 : Mixed 111031 111032 := r111031
private theorem h79_81 : Mixed 111030 111032 := mixed_join (b:=111031) h79_80 h80_81
private theorem h78_81 : Mixed 111029 111032 := mixed_join (b:=111030) h78_79 h79_81
private theorem h81_82 : Mixed 111032 111043 := g111031
private theorem h82_83 : Mixed 111043 111044 := r111043
private theorem h83_84 : Mixed 111044 111049 := g111043
private theorem h82_84 : Mixed 111043 111049 := mixed_join (b:=111044) h82_83 h83_84
private theorem h81_84 : Mixed 111032 111049 := mixed_join (b:=111043) h81_82 h82_84
private theorem h78_84 : Mixed 111029 111049 := mixed_join (b:=111032) h78_81 h81_84
private theorem h72_84 : Mixed 110969 111049 := mixed_join (b:=111029) h72_78 h78_84
private theorem h84_85 : Mixed 111049 111050 := r111049
private theorem h85_86 : Mixed 111050 111053 := g111049
private theorem h86_87 : Mixed 111053 111054 := r111053
private theorem h85_87 : Mixed 111050 111054 := mixed_join (b:=111053) h85_86 h86_87
private theorem h84_87 : Mixed 111049 111054 := mixed_join (b:=111050) h84_85 h85_87
private theorem h87_88 : Mixed 111054 111091 := g111053
private theorem h88_89 : Mixed 111091 111092 := r111091
private theorem h89_90 : Mixed 111092 111103 := g111091
private theorem h88_90 : Mixed 111091 111103 := mixed_join (b:=111092) h88_89 h89_90
private theorem h87_90 : Mixed 111054 111103 := mixed_join (b:=111091) h87_88 h88_90
private theorem h84_90 : Mixed 111049 111103 := mixed_join (b:=111054) h84_87 h87_90
private theorem h90_91 : Mixed 111103 111104 := r111103
private theorem h91_92 : Mixed 111104 111109 := g111103
private theorem h92_93 : Mixed 111109 111110 := r111109
private theorem h91_93 : Mixed 111104 111110 := mixed_join (b:=111109) h91_92 h92_93
private theorem h90_93 : Mixed 111103 111110 := mixed_join (b:=111104) h90_91 h91_93
private theorem h93_94 : Mixed 111110 111119 := g111109
private theorem h94_95 : Mixed 111119 111120 := r111119
private theorem h95_96 : Mixed 111120 111121 := g111119
private theorem h94_96 : Mixed 111119 111121 := mixed_join (b:=111120) h94_95 h95_96
private theorem h93_96 : Mixed 111110 111121 := mixed_join (b:=111119) h93_94 h94_96
private theorem h90_96 : Mixed 111103 111121 := mixed_join (b:=111110) h90_93 h93_96
private theorem h84_96 : Mixed 111049 111121 := mixed_join (b:=111103) h84_90 h90_96
private theorem h72_96 : Mixed 110969 111121 := mixed_join (b:=111049) h72_84 h84_96
private theorem h48_96 : Mixed 110879 111121 := mixed_join (b:=110969) h48_72 h72_96
private theorem h0_96 : Mixed 110581 111121 := mixed_join (b:=110879) h0_48 h48_96
public theorem rows : Mixed 110581 111121 := h0_96
end ButheNumeric.Rect.RectGroup221
