module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup246
private theorem s124513x0_1 : Sum (candidate 124513) 1 117 127 := checked (by decide +kernel)
private theorem p124513x0_1 : Sum (page 124513) 0 32 7407 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124513x1_2 : Sum (page 124513) 32 32 (-5937) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124513x2_3 : Sum (page 124513) 64 3 4020 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124513x1_3 : Sum (page 124513) 32 35 (-1917) := join (a:=32) (n:=32) (m:=3) (z:=(-5937)) (w:=4020) p124513x1_2 p124513x2_3
private theorem p124513x0_3 : Sum (page 124513) 0 67 5490 := join (a:=0) (n:=32) (m:=35) (z:=7407) (w:=(-1917)) p124513x0_1 p124513x1_3
private theorem r124513 : Mixed 124513 124514 := rect_one (certify (K:=117) (blocks:=67) (s:=127) (t:=5490) (by decide +kernel) s124513x0_1 p124513x0_3 (by decide +kernel))
private theorem g124513 : Mixed 124514 124529 := from_sparse (skip_interval (n:=15) (w:=0x4006020c8100e0201821de02148101202) (by decide +kernel))
private theorem s124529x0_1 : Sum (candidate 124529) 1 117 112 := checked (by decide +kernel)
private theorem p124529x0_1 : Sum (page 124529) 0 32 7439 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124529x1_2 : Sum (page 124529) 32 32 (-5960) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124529x2_3 : Sum (page 124529) 64 3 4026 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124529x1_3 : Sum (page 124529) 32 35 (-1934) := join (a:=32) (n:=32) (m:=3) (z:=(-5960)) (w:=4026) p124529x1_2 p124529x2_3
private theorem p124529x0_3 : Sum (page 124529) 0 67 5505 := join (a:=0) (n:=32) (m:=35) (z:=7439) (w:=(-1934)) p124529x0_1 p124529x1_3
private theorem r124529 : Mixed 124529 124530 := rect_one (certify (K:=117) (blocks:=67) (s:=112) (t:=5505) (by decide +kernel) s124529x0_1 p124529x0_3 (by decide +kernel))
private theorem g124529 : Mixed 124530 124541 := from_sparse (skip_interval (n:=11) (w:=0x100602038200a02048101602) (by decide +kernel))
private theorem s124541x0_1 : Sum (candidate 124541) 1 117 132 := checked (by decide +kernel)
private theorem p124541x0_1 : Sum (page 124541) 0 32 7403 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124541x1_2 : Sum (page 124541) 32 32 (-5943) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124541x2_3 : Sum (page 124541) 64 3 4025 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124541x1_3 : Sum (page 124541) 32 35 (-1918) := join (a:=32) (n:=32) (m:=3) (z:=(-5943)) (w:=4025) p124541x1_2 p124541x2_3
private theorem p124541x0_3 : Sum (page 124541) 0 67 5485 := join (a:=0) (n:=32) (m:=35) (z:=7403) (w:=(-1918)) p124541x0_1 p124541x1_3
private theorem r124541 : Mixed 124541 124542 := rect_one (certify (K:=117) (blocks:=67) (s:=132) (t:=5485) (by decide +kernel) s124541x0_1 p124541x0_3 (by decide +kernel))
private theorem g124541 : Mixed 124542 124543 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s124543x0_1 : Sum (candidate 124543) 1 117 144 := checked (by decide +kernel)
private theorem p124543x0_1 : Sum (page 124543) 0 32 7393 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124543x1_2 : Sum (page 124543) 32 32 (-5945) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124543x2_3 : Sum (page 124543) 64 3 4025 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124543x1_3 : Sum (page 124543) 32 35 (-1920) := join (a:=32) (n:=32) (m:=3) (z:=(-5945)) (w:=4025) p124543x1_2 p124543x2_3
private theorem p124543x0_3 : Sum (page 124543) 0 67 5473 := join (a:=0) (n:=32) (m:=35) (z:=7393) (w:=(-1920)) p124543x0_1 p124543x1_3
private theorem r124543 : Mixed 124543 124544 := rect_one (certify (K:=117) (blocks:=67) (s:=144) (t:=5473) (by decide +kernel) s124543x0_1 p124543x0_3 (by decide +kernel))
private theorem g124543 : Mixed 124544 124561 := from_sparse (skip_interval (n:=17) (w:=0x109080806040280816080d8087604868080680) (by decide +kernel))
private theorem s124561x0_1 : Sum (candidate 124561) 1 117 146 := checked (by decide +kernel)
private theorem p124561x0_1 : Sum (page 124561) 0 32 7373 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124561x1_2 : Sum (page 124561) 32 32 (-5930) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124561x2_3 : Sum (page 124561) 64 3 4028 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124561x1_3 : Sum (page 124561) 32 35 (-1902) := join (a:=32) (n:=32) (m:=3) (z:=(-5930)) (w:=4028) p124561x1_2 p124561x2_3
private theorem p124561x0_3 : Sum (page 124561) 0 67 5471 := join (a:=0) (n:=32) (m:=35) (z:=7373) (w:=(-1902)) p124561x0_1 p124561x1_3
private theorem r124561 : Mixed 124561 124562 := rect_one (certify (K:=117) (blocks:=67) (s:=146) (t:=5471) (by decide +kernel) s124561x0_1 p124561x0_3 (by decide +kernel))
private theorem g124561 : Mixed 124562 124567 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s124567x0_1 : Sum (candidate 124567) 1 117 151 := checked (by decide +kernel)
private theorem p124567x0_1 : Sum (page 124567) 0 32 7376 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124567x1_2 : Sum (page 124567) 32 32 (-5939) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124567x2_3 : Sum (page 124567) 64 3 4029 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124567x1_3 : Sum (page 124567) 32 35 (-1910) := join (a:=32) (n:=32) (m:=3) (z:=(-5939)) (w:=4029) p124567x1_2 p124567x2_3
private theorem p124567x0_3 : Sum (page 124567) 0 67 5466 := join (a:=0) (n:=32) (m:=35) (z:=7376) (w:=(-1910)) p124567x0_1 p124567x1_3
private theorem r124567 : Mixed 124567 124568 := rect_one (certify (K:=117) (blocks:=67) (s:=151) (t:=5466) (by decide +kernel) s124567x0_1 p124567x0_3 (by decide +kernel))
private theorem g124567 : Mixed 124568 124577 := from_sparse (skip_interval (n:=9) (w:=0x200180ab604158081208) (by decide +kernel))
private theorem s124577x0_1 : Sum (candidate 124577) 1 117 139 := checked (by decide +kernel)
private theorem p124577x0_1 : Sum (page 124577) 0 32 7380 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124577x1_2 : Sum (page 124577) 32 32 (-5935) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124577x2_3 : Sum (page 124577) 64 3 4033 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124577x1_3 : Sum (page 124577) 32 35 (-1902) := join (a:=32) (n:=32) (m:=3) (z:=(-5935)) (w:=4033) p124577x1_2 p124577x2_3
private theorem p124577x0_3 : Sum (page 124577) 0 67 5478 := join (a:=0) (n:=32) (m:=35) (z:=7380) (w:=(-1902)) p124577x0_1 p124577x1_3
private theorem r124577 : Mixed 124577 124578 := rect_one (certify (K:=117) (blocks:=67) (s:=139) (t:=5478) (by decide +kernel) s124577x0_1 p124577x0_3 (by decide +kernel))
private theorem g124577 : Mixed 124578 124601 := from_sparse (skip_interval (n:=23) (w:=0x200602058100a02018402e020f8101202028202602018100e02) (by decide +kernel))
private theorem s124601x0_1 : Sum (candidate 124601) 1 116 109 := checked (by decide +kernel)
private theorem p124601x0_1 : Sum (page 124601) 0 32 7387 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124601x1_2 : Sum (page 124601) 32 32 (-5954) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124601x2_3 : Sum (page 124601) 64 3 4027 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124601x1_3 : Sum (page 124601) 32 35 (-1927) := join (a:=32) (n:=32) (m:=3) (z:=(-5954)) (w:=4027) p124601x1_2 p124601x2_3
private theorem p124601x0_3 : Sum (page 124601) 0 67 5460 := join (a:=0) (n:=32) (m:=35) (z:=7387) (w:=(-1927)) p124601x0_1 p124601x1_3
private theorem r124601 : Mixed 124601 124602 := rect_one (certify (K:=116) (blocks:=67) (s:=109) (t:=5460) (by decide +kernel) s124601x0_1 p124601x0_3 (by decide +kernel))
private theorem g124601 : Mixed 124602 124609 := from_sparse (skip_interval (n:=7) (w:=0x10062020d8106a02) (by decide +kernel))
private theorem s124609x0_1 : Sum (candidate 124609) 1 116 122 := checked (by decide +kernel)
private theorem p124609x0_1 : Sum (page 124609) 0 32 7358 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124609x1_2 : Sum (page 124609) 32 32 (-5932) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124609x2_3 : Sum (page 124609) 64 3 4021 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124609x1_3 : Sum (page 124609) 32 35 (-1911) := join (a:=32) (n:=32) (m:=3) (z:=(-5932)) (w:=4021) p124609x1_2 p124609x2_3
private theorem p124609x0_3 : Sum (page 124609) 0 67 5447 := join (a:=0) (n:=32) (m:=35) (z:=7358) (w:=(-1911)) p124609x0_1 p124609x1_3
private theorem r124609 : Mixed 124609 124610 := rect_one (certify (K:=116) (blocks:=67) (s:=122) (t:=5447) (by decide +kernel) s124609x0_1 p124609x0_3 (by decide +kernel))
private theorem g124609 : Mixed 124610 124633 := from_sparse (skip_interval (n:=23) (w:=0x201a020181022023e8401202038101602018200a020e8100602) (by decide +kernel))
private theorem s124633x0_1 : Sum (candidate 124633) 1 116 144 := checked (by decide +kernel)
private theorem p124633x0_1 : Sum (page 124633) 0 32 7374 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124633x1_2 : Sum (page 124633) 32 32 (-5968) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124633x2_3 : Sum (page 124633) 64 3 4019 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124633x1_3 : Sum (page 124633) 32 35 (-1949) := join (a:=32) (n:=32) (m:=3) (z:=(-5968)) (w:=4019) p124633x1_2 p124633x2_3
private theorem p124633x0_3 : Sum (page 124633) 0 67 5425 := join (a:=0) (n:=32) (m:=35) (z:=7374) (w:=(-1949)) p124633x0_1 p124633x1_3
private theorem r124633 : Mixed 124633 124634 := rect_one (certify (K:=116) (blocks:=67) (s:=144) (t:=5425) (by decide +kernel) s124633x0_1 p124633x0_3 (by decide +kernel))
private theorem g124633 : Mixed 124634 124643 := from_sparse (skip_interval (n:=9) (w:=0x204880e2020b8100602) (by decide +kernel))
private theorem s124643x0_1 : Sum (candidate 124643) 1 116 139 := checked (by decide +kernel)
private theorem p124643x0_1 : Sum (page 124643) 0 32 7376 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124643x1_2 : Sum (page 124643) 32 32 (-5961) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124643x2_3 : Sum (page 124643) 64 3 4015 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124643x1_3 : Sum (page 124643) 32 35 (-1946) := join (a:=32) (n:=32) (m:=3) (z:=(-5961)) (w:=4015) p124643x1_2 p124643x2_3
private theorem p124643x0_3 : Sum (page 124643) 0 67 5430 := join (a:=0) (n:=32) (m:=35) (z:=7376) (w:=(-1946)) p124643x0_1 p124643x1_3
private theorem r124643 : Mixed 124643 124644 := rect_one (certify (K:=116) (blocks:=67) (s:=139) (t:=5430) (by decide +kernel) s124643x0_1 p124643x0_3 (by decide +kernel))
private theorem g124643 : Mixed 124644 124669 := from_sparse (skip_interval (n:=25) (w:=0x41d8080608038082204098081a100280806040f8080e08018080a04) (by decide +kernel))
private theorem s124669x0_1 : Sum (candidate 124669) 1 116 147 := checked (by decide +kernel)
private theorem p124669x0_1 : Sum (page 124669) 0 32 7363 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124669x1_2 : Sum (page 124669) 32 32 (-5956) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124669x2_3 : Sum (page 124669) 64 3 4015 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124669x1_3 : Sum (page 124669) 32 35 (-1941) := join (a:=32) (n:=32) (m:=3) (z:=(-5956)) (w:=4015) p124669x1_2 p124669x2_3
private theorem p124669x0_3 : Sum (page 124669) 0 67 5422 := join (a:=0) (n:=32) (m:=35) (z:=7363) (w:=(-1941)) p124669x0_1 p124669x1_3
private theorem r124669 : Mixed 124669 124670 := rect_one (certify (K:=116) (blocks:=67) (s:=147) (t:=5422) (by decide +kernel) s124669x0_1 p124669x0_3 (by decide +kernel))
private theorem g124669 : Mixed 124670 124673 := from_sparse (skip_interval (n:=3) (w:=0x4000602) (by decide +kernel))
private theorem s124673x0_1 : Sum (candidate 124673) 1 116 152 := checked (by decide +kernel)
private theorem p124673x0_1 : Sum (page 124673) 0 32 7350 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124673x1_2 : Sum (page 124673) 32 32 (-5949) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124673x2_3 : Sum (page 124673) 64 3 4016 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124673x1_3 : Sum (page 124673) 32 35 (-1933) := join (a:=32) (n:=32) (m:=3) (z:=(-5949)) (w:=4016) p124673x1_2 p124673x2_3
private theorem p124673x0_3 : Sum (page 124673) 0 67 5417 := join (a:=0) (n:=32) (m:=35) (z:=7350) (w:=(-1933)) p124673x0_1 p124673x1_3
private theorem r124673 : Mixed 124673 124674 := rect_one (certify (K:=116) (blocks:=67) (s:=152) (t:=5417) (by decide +kernel) s124673x0_1 p124673x0_3 (by decide +kernel))
private theorem g124673 : Mixed 124674 124679 := from_sparse (skip_interval (n:=5) (w:=0x2048103202) (by decide +kernel))
private theorem s124679x0_1 : Sum (candidate 124679) 1 116 157 := checked (by decide +kernel)
private theorem p124679x0_1 : Sum (page 124679) 0 32 7345 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124679x1_2 : Sum (page 124679) 32 32 (-5945) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124679x2_3 : Sum (page 124679) 64 3 4012 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124679x1_3 : Sum (page 124679) 32 35 (-1933) := join (a:=32) (n:=32) (m:=3) (z:=(-5945)) (w:=4012) p124679x1_2 p124679x2_3
private theorem p124679x0_3 : Sum (page 124679) 0 67 5412 := join (a:=0) (n:=32) (m:=35) (z:=7345) (w:=(-1933)) p124679x0_1 p124679x1_3
private theorem r124679 : Mixed 124679 124680 := rect_one (certify (K:=116) (blocks:=67) (s:=157) (t:=5412) (by decide +kernel) s124679x0_1 p124679x0_3 (by decide +kernel))
private theorem g124679 : Mixed 124680 124693 := from_sparse (skip_interval (n:=13) (w:=0x4038080610218080a04018085208) (by decide +kernel))
private theorem s124693x0_1 : Sum (candidate 124693) 1 116 152 := checked (by decide +kernel)
private theorem p124693x0_1 : Sum (page 124693) 0 32 7337 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124693x1_2 : Sum (page 124693) 32 32 (-5932) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124693x2_3 : Sum (page 124693) 64 3 4012 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124693x1_3 : Sum (page 124693) 32 35 (-1920) := join (a:=32) (n:=32) (m:=3) (z:=(-5932)) (w:=4012) p124693x1_2 p124693x2_3
private theorem p124693x0_3 : Sum (page 124693) 0 67 5417 := join (a:=0) (n:=32) (m:=35) (z:=7337) (w:=(-1920)) p124693x0_1 p124693x1_3
private theorem r124693 : Mixed 124693 124694 := rect_one (certify (K:=116) (blocks:=67) (s:=152) (t:=5417) (by decide +kernel) s124693x0_1 p124693x0_3 (by decide +kernel))
private theorem g124693 : Mixed 124694 124699 := from_sparse (skip_interval (n:=5) (w:=0x2098201202) (by decide +kernel))
private theorem s124699x0_1 : Sum (candidate 124699) 1 116 137 := checked (by decide +kernel)
private theorem p124699x0_1 : Sum (page 124699) 0 32 7346 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124699x1_2 : Sum (page 124699) 32 32 (-5925) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124699x2_3 : Sum (page 124699) 64 3 4011 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124699x1_3 : Sum (page 124699) 32 35 (-1914) := join (a:=32) (n:=32) (m:=3) (z:=(-5925)) (w:=4011) p124699x1_2 p124699x2_3
private theorem p124699x0_3 : Sum (page 124699) 0 67 5432 := join (a:=0) (n:=32) (m:=35) (z:=7346) (w:=(-1914)) p124699x0_1 p124699x1_3
private theorem r124699 : Mixed 124699 124700 := rect_one (certify (K:=116) (blocks:=67) (s:=137) (t:=5432) (by decide +kernel) s124699x0_1 p124699x0_3 (by decide +kernel))
private theorem g124699 : Mixed 124700 124703 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s124703x0_1 : Sum (candidate 124703) 1 116 143 := checked (by decide +kernel)
private theorem p124703x0_1 : Sum (page 124703) 0 32 7348 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124703x1_2 : Sum (page 124703) 32 32 (-5935) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124703x2_3 : Sum (page 124703) 64 3 4013 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124703x1_3 : Sum (page 124703) 32 35 (-1922) := join (a:=32) (n:=32) (m:=3) (z:=(-5935)) (w:=4013) p124703x1_2 p124703x2_3
private theorem p124703x0_3 : Sum (page 124703) 0 67 5426 := join (a:=0) (n:=32) (m:=35) (z:=7348) (w:=(-1922)) p124703x0_1 p124703x1_3
private theorem r124703 : Mixed 124703 124704 := rect_one (certify (K:=116) (blocks:=67) (s:=143) (t:=5426) (by decide +kernel) s124703x0_1 p124703x0_3 (by decide +kernel))
private theorem g124703 : Mixed 124704 124717 := from_sparse (skip_interval (n:=13) (w:=0x40280836089b8081a04018080a20) (by decide +kernel))
private theorem s124717x0_1 : Sum (candidate 124717) 1 116 153 := checked (by decide +kernel)
private theorem p124717x0_1 : Sum (page 124717) 0 32 7345 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124717x1_2 : Sum (page 124717) 32 32 (-5939) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124717x2_3 : Sum (page 124717) 64 3 4010 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124717x1_3 : Sum (page 124717) 32 35 (-1929) := join (a:=32) (n:=32) (m:=3) (z:=(-5939)) (w:=4010) p124717x1_2 p124717x2_3
private theorem p124717x0_3 : Sum (page 124717) 0 67 5416 := join (a:=0) (n:=32) (m:=35) (z:=7345) (w:=(-1929)) p124717x0_1 p124717x1_3
private theorem r124717 : Mixed 124717 124718 := rect_one (certify (K:=116) (blocks:=67) (s:=153) (t:=5416) (by decide +kernel) s124717x0_1 p124717x0_3 (by decide +kernel))
private theorem g124717 : Mixed 124718 124721 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s124721x0_1 : Sum (candidate 124721) 1 116 146 := checked (by decide +kernel)
private theorem p124721x0_1 : Sum (page 124721) 0 32 7338 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124721x1_2 : Sum (page 124721) 32 32 (-5932) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124721x2_3 : Sum (page 124721) 64 3 4017 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124721x1_3 : Sum (page 124721) 32 35 (-1915) := join (a:=32) (n:=32) (m:=3) (z:=(-5932)) (w:=4017) p124721x1_2 p124721x2_3
private theorem p124721x0_3 : Sum (page 124721) 0 67 5423 := join (a:=0) (n:=32) (m:=35) (z:=7338) (w:=(-1915)) p124721x0_1 p124721x1_3
private theorem r124721 : Mixed 124721 124722 := rect_one (certify (K:=116) (blocks:=67) (s:=146) (t:=5423) (by decide +kernel) s124721x0_1 p124721x0_3 (by decide +kernel))
private theorem g124721 : Mixed 124722 124739 := from_sparse (skip_interval (n:=17) (w:=0x2019000a02038101202058204a02018117e02) (by decide +kernel))
private theorem s124739x0_1 : Sum (candidate 124739) 1 116 126 := checked (by decide +kernel)
private theorem p124739x0_1 : Sum (page 124739) 0 32 7359 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124739x1_2 : Sum (page 124739) 32 32 (-5939) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124739x2_3 : Sum (page 124739) 64 3 4023 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124739x1_3 : Sum (page 124739) 32 35 (-1916) := join (a:=32) (n:=32) (m:=3) (z:=(-5939)) (w:=4023) p124739x1_2 p124739x2_3
private theorem p124739x0_3 : Sum (page 124739) 0 67 5443 := join (a:=0) (n:=32) (m:=35) (z:=7359) (w:=(-1916)) p124739x0_1 p124739x1_3
private theorem r124739 : Mixed 124739 124740 := rect_one (certify (K:=116) (blocks:=67) (s:=126) (t:=5443) (by decide +kernel) s124739x0_1 p124739x0_3 (by decide +kernel))
private theorem g124739 : Mixed 124740 124753 := from_sparse (skip_interval (n:=13) (w:=0x103c8081204038080a08018089e04) (by decide +kernel))
private theorem s124753x0_1 : Sum (candidate 124753) 1 116 114 := checked (by decide +kernel)
private theorem p124753x0_1 : Sum (page 124753) 0 32 7363 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124753x1_2 : Sum (page 124753) 32 32 (-5930) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124753x2_3 : Sum (page 124753) 64 3 4022 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124753x1_3 : Sum (page 124753) 32 35 (-1908) := join (a:=32) (n:=32) (m:=3) (z:=(-5930)) (w:=4022) p124753x1_2 p124753x2_3
private theorem p124753x0_3 : Sum (page 124753) 0 67 5455 := join (a:=0) (n:=32) (m:=35) (z:=7363) (w:=(-1908)) p124753x0_1 p124753x1_3
private theorem r124753 : Mixed 124753 124754 := rect_one (certify (K:=116) (blocks:=67) (s:=114) (t:=5455) (by decide +kernel) s124753x0_1 p124753x0_3 (by decide +kernel))
private theorem g124753 : Mixed 124754 124759 := from_sparse (skip_interval (n:=5) (w:=0x2248100602) (by decide +kernel))
private theorem s124759x0_1 : Sum (candidate 124759) 1 116 120 := checked (by decide +kernel)
private theorem p124759x0_1 : Sum (page 124759) 0 32 7387 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124759x1_2 : Sum (page 124759) 32 32 (-5958) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124759x2_3 : Sum (page 124759) 64 3 4020 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124759x1_3 : Sum (page 124759) 32 35 (-1938) := join (a:=32) (n:=32) (m:=3) (z:=(-5958)) (w:=4020) p124759x1_2 p124759x2_3
private theorem p124759x0_3 : Sum (page 124759) 0 67 5449 := join (a:=0) (n:=32) (m:=35) (z:=7387) (w:=(-1938)) p124759x0_1 p124759x1_3
private theorem r124759 : Mixed 124759 124760 := rect_one (certify (K:=116) (blocks:=67) (s:=120) (t:=5449) (by decide +kernel) s124759x0_1 p124759x0_3 (by decide +kernel))
private theorem g124759 : Mixed 124760 124769 := from_sparse (skip_interval (n:=9) (w:=0x200d8080a04088080608) (by decide +kernel))
private theorem s124769x0_1 : Sum (candidate 124769) 1 116 114 := checked (by decide +kernel)
private theorem p124769x0_1 : Sum (page 124769) 0 32 7359 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124769x1_2 : Sum (page 124769) 32 32 (-5928) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124769x2_3 : Sum (page 124769) 64 3 4024 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124769x1_3 : Sum (page 124769) 32 35 (-1904) := join (a:=32) (n:=32) (m:=3) (z:=(-5928)) (w:=4024) p124769x1_2 p124769x2_3
private theorem p124769x0_3 : Sum (page 124769) 0 67 5455 := join (a:=0) (n:=32) (m:=35) (z:=7359) (w:=(-1904)) p124769x0_1 p124769x1_3
private theorem r124769 : Mixed 124769 124770 := rect_one (certify (K:=116) (blocks:=67) (s:=114) (t:=5455) (by decide +kernel) s124769x0_1 p124769x0_3 (by decide +kernel))
private theorem g124769 : Mixed 124770 124771 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s124771x0_1 : Sum (candidate 124771) 1 116 125 := checked (by decide +kernel)
private theorem p124771x0_1 : Sum (page 124771) 0 32 7354 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124771x1_2 : Sum (page 124771) 32 32 (-5933) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124771x2_3 : Sum (page 124771) 64 3 4023 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124771x1_3 : Sum (page 124771) 32 35 (-1910) := join (a:=32) (n:=32) (m:=3) (z:=(-5933)) (w:=4023) p124771x1_2 p124771x2_3
private theorem p124771x0_3 : Sum (page 124771) 0 67 5444 := join (a:=0) (n:=32) (m:=35) (z:=7354) (w:=(-1910)) p124771x0_1 p124771x1_3
private theorem r124771 : Mixed 124771 124772 := rect_one (certify (K:=116) (blocks:=67) (s:=125) (t:=5444) (by decide +kernel) s124771x0_1 p124771x0_3 (by decide +kernel))
private theorem g124771 : Mixed 124772 124777 := from_sparse (skip_interval (n:=5) (w:=0x80c8080604) (by decide +kernel))
private theorem s124777x0_1 : Sum (candidate 124777) 1 116 150 := checked (by decide +kernel)
private theorem p124777x0_1 : Sum (page 124777) 0 32 7321 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124777x1_2 : Sum (page 124777) 32 32 (-5930) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124777x2_3 : Sum (page 124777) 64 3 4028 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124777x1_3 : Sum (page 124777) 32 35 (-1902) := join (a:=32) (n:=32) (m:=3) (z:=(-5930)) (w:=4028) p124777x1_2 p124777x2_3
private theorem p124777x0_3 : Sum (page 124777) 0 67 5419 := join (a:=0) (n:=32) (m:=35) (z:=7321) (w:=(-1902)) p124777x0_1 p124777x1_3
private theorem r124777 : Mixed 124777 124778 := rect_one (certify (K:=116) (blocks:=67) (s:=150) (t:=5419) (by decide +kernel) s124777x0_1 p124777x0_3 (by decide +kernel))
private theorem g124777 : Mixed 124778 124781 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s124781x0_1 : Sum (candidate 124781) 1 116 147 := checked (by decide +kernel)
private theorem p124781x0_1 : Sum (page 124781) 0 32 7334 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124781x1_2 : Sum (page 124781) 32 32 (-5942) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124781x2_3 : Sum (page 124781) 64 3 4030 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124781x1_3 : Sum (page 124781) 32 35 (-1912) := join (a:=32) (n:=32) (m:=3) (z:=(-5942)) (w:=4030) p124781x1_2 p124781x2_3
private theorem p124781x0_3 : Sum (page 124781) 0 67 5422 := join (a:=0) (n:=32) (m:=35) (z:=7334) (w:=(-1912)) p124781x0_1 p124781x1_3
private theorem r124781 : Mixed 124781 124782 := rect_one (certify (K:=116) (blocks:=67) (s:=147) (t:=5422) (by decide +kernel) s124781x0_1 p124781x0_3 (by decide +kernel))
private theorem g124781 : Mixed 124782 124783 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s124783x0_1 : Sum (candidate 124783) 1 116 143 := checked (by decide +kernel)
private theorem p124783x0_1 : Sum (page 124783) 0 32 7335 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124783x1_2 : Sum (page 124783) 32 32 (-5939) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124783x2_3 : Sum (page 124783) 64 3 4030 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124783x1_3 : Sum (page 124783) 32 35 (-1909) := join (a:=32) (n:=32) (m:=3) (z:=(-5939)) (w:=4030) p124783x1_2 p124783x2_3
private theorem p124783x0_3 : Sum (page 124783) 0 67 5426 := join (a:=0) (n:=32) (m:=35) (z:=7335) (w:=(-1909)) p124783x0_1 p124783x1_3
private theorem r124783 : Mixed 124783 124784 := rect_one (certify (K:=116) (blocks:=67) (s:=143) (t:=5426) (by decide +kernel) s124783x0_1 p124783x0_3 (by decide +kernel))
private theorem g124783 : Mixed 124784 124793 := from_sparse (skip_interval (n:=9) (w:=0x8018080e04068081210) (by decide +kernel))
private theorem s124793x0_1 : Sum (candidate 124793) 1 116 128 := checked (by decide +kernel)
private theorem p124793x0_1 : Sum (page 124793) 0 32 7359 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124793x1_2 : Sum (page 124793) 32 32 (-5945) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124793x2_3 : Sum (page 124793) 64 3 4027 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124793x1_3 : Sum (page 124793) 32 35 (-1918) := join (a:=32) (n:=32) (m:=3) (z:=(-5945)) (w:=4027) p124793x1_2 p124793x2_3
private theorem p124793x0_3 : Sum (page 124793) 0 67 5441 := join (a:=0) (n:=32) (m:=35) (z:=7359) (w:=(-1918)) p124793x0_1 p124793x1_3
private theorem r124793 : Mixed 124793 124794 := rect_one (certify (K:=116) (blocks:=67) (s:=128) (t:=5441) (by decide +kernel) s124793x0_1 p124793x0_3 (by decide +kernel))
private theorem g124793 : Mixed 124794 124799 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s124799x0_1 : Sum (candidate 124799) 1 116 117 := checked (by decide +kernel)
private theorem p124799x0_1 : Sum (page 124799) 0 32 7361 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124799x1_2 : Sum (page 124799) 32 32 (-5938) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124799x2_3 : Sum (page 124799) 64 3 4029 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124799x1_3 : Sum (page 124799) 32 35 (-1909) := join (a:=32) (n:=32) (m:=3) (z:=(-5938)) (w:=4029) p124799x1_2 p124799x2_3
private theorem p124799x0_3 : Sum (page 124799) 0 67 5452 := join (a:=0) (n:=32) (m:=35) (z:=7361) (w:=(-1909)) p124799x0_1 p124799x1_3
private theorem r124799 : Mixed 124799 124800 := rect_one (certify (K:=116) (blocks:=67) (s:=117) (t:=5452) (by decide +kernel) s124799x0_1 p124799x0_3 (by decide +kernel))
private theorem g124799 : Mixed 124800 124819 := from_sparse (skip_interval (n:=19) (w:=0x80e10018081a04098080608448080a04048084a80) (by decide +kernel))
private theorem s124819x0_1 : Sum (candidate 124819) 1 116 129 := checked (by decide +kernel)
private theorem p124819x0_1 : Sum (page 124819) 0 32 7373 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124819x1_2 : Sum (page 124819) 32 32 (-5957) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124819x2_3 : Sum (page 124819) 64 3 4024 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124819x1_3 : Sum (page 124819) 32 35 (-1933) := join (a:=32) (n:=32) (m:=3) (z:=(-5957)) (w:=4024) p124819x1_2 p124819x2_3
private theorem p124819x0_3 : Sum (page 124819) 0 67 5440 := join (a:=0) (n:=32) (m:=35) (z:=7373) (w:=(-1933)) p124819x0_1 p124819x1_3
private theorem r124819 : Mixed 124819 124820 := rect_one (certify (K:=116) (blocks:=67) (s:=129) (t:=5440) (by decide +kernel) s124819x0_1 p124819x0_3 (by decide +kernel))
private theorem g124819 : Mixed 124820 124823 := from_sparse (skip_interval (n:=3) (w:=0x8a204) (by decide +kernel))
private theorem s124823x0_1 : Sum (candidate 124823) 1 116 121 := checked (by decide +kernel)
private theorem p124823x0_1 : Sum (page 124823) 0 32 7386 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124823x1_2 : Sum (page 124823) 32 32 (-5958) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124823x2_3 : Sum (page 124823) 64 3 4020 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124823x1_3 : Sum (page 124823) 32 35 (-1938) := join (a:=32) (n:=32) (m:=3) (z:=(-5958)) (w:=4020) p124823x1_2 p124823x2_3
private theorem p124823x0_3 : Sum (page 124823) 0 67 5448 := join (a:=0) (n:=32) (m:=35) (z:=7386) (w:=(-1938)) p124823x0_1 p124823x1_3
private theorem r124823 : Mixed 124823 124824 := rect_one (certify (K:=116) (blocks:=67) (s:=121) (t:=5448) (by decide +kernel) s124823x0_1 p124823x0_3 (by decide +kernel))
private theorem g124823 : Mixed 124824 124847 := from_sparse (skip_interval (n:=23) (w:=0x8060441808fe08048083e04028080620038085604018083208) (by decide +kernel))
private theorem s124847x0_1 : Sum (candidate 124847) 1 116 95 := checked (by decide +kernel)
private theorem p124847x0_1 : Sum (page 124847) 0 32 7388 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124847x1_2 : Sum (page 124847) 32 32 (-5932) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124847x2_3 : Sum (page 124847) 64 3 4018 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124847x1_3 : Sum (page 124847) 32 35 (-1914) := join (a:=32) (n:=32) (m:=3) (z:=(-5932)) (w:=4018) p124847x1_2 p124847x2_3
private theorem p124847x0_3 : Sum (page 124847) 0 67 5474 := join (a:=0) (n:=32) (m:=35) (z:=7388) (w:=(-1914)) p124847x0_1 p124847x1_3
private theorem r124847 : Mixed 124847 124848 := rect_one (certify (K:=116) (blocks:=67) (s:=95) (t:=5474) (by decide +kernel) s124847x0_1 p124847x0_3 (by decide +kernel))
private theorem g124847 : Mixed 124848 124853 := from_sparse (skip_interval (n:=5) (w:=0x4018082610) (by decide +kernel))
private theorem s124853x0_1 : Sum (candidate 124853) 1 116 101 := checked (by decide +kernel)
private theorem p124853x0_1 : Sum (page 124853) 0 32 7396 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124853x1_2 : Sum (page 124853) 32 32 (-5953) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124853x2_3 : Sum (page 124853) 64 3 4025 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124853x1_3 : Sum (page 124853) 32 35 (-1928) := join (a:=32) (n:=32) (m:=3) (z:=(-5953)) (w:=4025) p124853x1_2 p124853x2_3
private theorem p124853x0_3 : Sum (page 124853) 0 67 5468 := join (a:=0) (n:=32) (m:=35) (z:=7396) (w:=(-1928)) p124853x0_1 p124853x1_3
private theorem r124853 : Mixed 124853 124854 := rect_one (certify (K:=116) (blocks:=67) (s:=101) (t:=5468) (by decide +kernel) s124853x0_1 p124853x0_3 (by decide +kernel))
private theorem g124853 : Mixed 124854 124897 := from_sparse (skip_interval (n:=43) (w:=0x800a02048115202238200602028101602018405e024b8103602038218202018102e02029000602058100e02048200a02) (by decide +kernel))
private theorem s124897x0_1 : Sum (candidate 124897) 1 116 110 := checked (by decide +kernel)
private theorem p124897x0_1 : Sum (page 124897) 0 32 7390 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124897x1_2 : Sum (page 124897) 32 32 (-5959) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124897x2_3 : Sum (page 124897) 64 3 4028 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124897x1_3 : Sum (page 124897) 32 35 (-1931) := join (a:=32) (n:=32) (m:=3) (z:=(-5959)) (w:=4028) p124897x1_2 p124897x2_3
private theorem p124897x0_3 : Sum (page 124897) 0 67 5459 := join (a:=0) (n:=32) (m:=35) (z:=7390) (w:=(-1931)) p124897x0_1 p124897x1_3
private theorem r124897 : Mixed 124897 124898 := rect_one (certify (K:=116) (blocks:=67) (s:=110) (t:=5459) (by decide +kernel) s124897x0_1 p124897x0_3 (by decide +kernel))
private theorem g124897 : Mixed 124898 124907 := from_sparse (skip_interval (n:=9) (w:=0x2018203a02188100602) (by decide +kernel))
private theorem s124907x0_1 : Sum (candidate 124907) 1 116 117 := checked (by decide +kernel)
private theorem p124907x0_1 : Sum (page 124907) 0 32 7380 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124907x1_2 : Sum (page 124907) 32 32 (-5947) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124907x2_3 : Sum (page 124907) 64 3 4019 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124907x1_3 : Sum (page 124907) 32 35 (-1928) := join (a:=32) (n:=32) (m:=3) (z:=(-5947)) (w:=4019) p124907x1_2 p124907x2_3
private theorem p124907x0_3 : Sum (page 124907) 0 67 5452 := join (a:=0) (n:=32) (m:=35) (z:=7380) (w:=(-1928)) p124907x0_1 p124907x1_3
private theorem r124907 : Mixed 124907 124908 := rect_one (certify (K:=116) (blocks:=67) (s:=117) (t:=5452) (by decide +kernel) s124907x0_1 p124907x0_3 (by decide +kernel))
private theorem g124907 : Mixed 124908 124909 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s124909x0_1 : Sum (candidate 124909) 1 116 115 := checked (by decide +kernel)
private theorem p124909x0_1 : Sum (page 124909) 0 32 7385 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124909x1_2 : Sum (page 124909) 32 32 (-5951) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124909x2_3 : Sum (page 124909) 64 3 4020 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124909x1_3 : Sum (page 124909) 32 35 (-1931) := join (a:=32) (n:=32) (m:=3) (z:=(-5951)) (w:=4020) p124909x1_2 p124909x2_3
private theorem p124909x0_3 : Sum (page 124909) 0 67 5454 := join (a:=0) (n:=32) (m:=35) (z:=7385) (w:=(-1931)) p124909x0_1 p124909x1_3
private theorem r124909 : Mixed 124909 124910 := rect_one (certify (K:=116) (blocks:=67) (s:=115) (t:=5454) (by decide +kernel) s124909x0_1 p124909x0_3 (by decide +kernel))
private theorem g124909 : Mixed 124910 124919 := from_sparse (skip_interval (n:=9) (w:=0x2018100a020b8401202) (by decide +kernel))
private theorem s124919x0_1 : Sum (candidate 124919) 1 116 108 := checked (by decide +kernel)
private theorem p124919x0_1 : Sum (page 124919) 0 32 7358 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124919x1_2 : Sum (page 124919) 32 32 (-5918) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124919x2_3 : Sum (page 124919) 64 3 4021 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124919x1_3 : Sum (page 124919) 32 35 (-1897) := join (a:=32) (n:=32) (m:=3) (z:=(-5918)) (w:=4021) p124919x1_2 p124919x2_3
private theorem p124919x0_3 : Sum (page 124919) 0 67 5461 := join (a:=0) (n:=32) (m:=35) (z:=7358) (w:=(-1897)) p124919x0_1 p124919x1_3
private theorem r124919 : Mixed 124919 124920 := rect_one (certify (K:=116) (blocks:=67) (s:=108) (t:=5461) (by decide +kernel) s124919x0_1 p124919x0_3 (by decide +kernel))
private theorem g124919 : Mixed 124920 124951 := from_sparse (skip_interval (n:=31) (w:=0x81604048080a1003808060433808ca0801808220487808363d058083204018086a08) (by decide +kernel))
private theorem s124951x0_1 : Sum (candidate 124951) 1 116 130 := checked (by decide +kernel)
private theorem p124951x0_1 : Sum (page 124951) 0 32 7355 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124951x1_2 : Sum (page 124951) 32 32 (-5935) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124951x2_3 : Sum (page 124951) 64 3 4019 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124951x1_3 : Sum (page 124951) 32 35 (-1916) := join (a:=32) (n:=32) (m:=3) (z:=(-5935)) (w:=4019) p124951x1_2 p124951x2_3
private theorem p124951x0_3 : Sum (page 124951) 0 67 5439 := join (a:=0) (n:=32) (m:=35) (z:=7355) (w:=(-1916)) p124951x0_1 p124951x1_3
private theorem r124951 : Mixed 124951 124952 := rect_one (certify (K:=116) (blocks:=67) (s:=130) (t:=5439) (by decide +kernel) s124951x0_1 p124951x0_3 (by decide +kernel))
private theorem g124951 : Mixed 124952 124979 := from_sparse (skip_interval (n:=27) (w:=0x806100c8085e04018081a08088081204098083a20018080e04028080608) (by decide +kernel))
private theorem s124979x0_1 : Sum (candidate 124979) 1 116 140 := checked (by decide +kernel)
private theorem p124979x0_1 : Sum (page 124979) 0 32 7363 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124979x1_2 : Sum (page 124979) 32 32 (-5945) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124979x2_3 : Sum (page 124979) 64 3 4011 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124979x1_3 : Sum (page 124979) 32 35 (-1934) := join (a:=32) (n:=32) (m:=3) (z:=(-5945)) (w:=4011) p124979x1_2 p124979x2_3
private theorem p124979x0_3 : Sum (page 124979) 0 67 5429 := join (a:=0) (n:=32) (m:=35) (z:=7363) (w:=(-1934)) p124979x0_1 p124979x1_3
private theorem r124979 : Mixed 124979 124980 := rect_one (certify (K:=116) (blocks:=67) (s:=140) (t:=5429) (by decide +kernel) s124979x0_1 p124979x0_3 (by decide +kernel))
private theorem g124979 : Mixed 124980 124981 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s124981x0_1 : Sum (candidate 124981) 1 116 152 := checked (by decide +kernel)
private theorem p124981x0_1 : Sum (page 124981) 0 32 7360 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124981x1_2 : Sum (page 124981) 32 32 (-5953) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124981x2_3 : Sum (page 124981) 64 3 4010 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124981x1_3 : Sum (page 124981) 32 35 (-1943) := join (a:=32) (n:=32) (m:=3) (z:=(-5953)) (w:=4010) p124981x1_2 p124981x2_3
private theorem p124981x0_3 : Sum (page 124981) 0 67 5417 := join (a:=0) (n:=32) (m:=35) (z:=7360) (w:=(-1943)) p124981x0_1 p124981x1_3
private theorem r124981 : Mixed 124981 124982 := rect_one (certify (K:=116) (blocks:=67) (s:=152) (t:=5417) (by decide +kernel) s124981x0_1 p124981x0_3 (by decide +kernel))
private theorem g124981 : Mixed 124982 124987 := from_sparse (skip_interval (n:=5) (w:=0x202820a202) (by decide +kernel))
private theorem s124987x0_1 : Sum (candidate 124987) 1 116 167 := checked (by decide +kernel)
private theorem p124987x0_1 : Sum (page 124987) 0 32 7346 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124987x1_2 : Sum (page 124987) 32 32 (-5952) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124987x2_3 : Sum (page 124987) 64 3 4008 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124987x1_3 : Sum (page 124987) 32 35 (-1944) := join (a:=32) (n:=32) (m:=3) (z:=(-5952)) (w:=4008) p124987x1_2 p124987x2_3
private theorem p124987x0_3 : Sum (page 124987) 0 67 5402 := join (a:=0) (n:=32) (m:=35) (z:=7346) (w:=(-1944)) p124987x0_1 p124987x1_3
private theorem r124987 : Mixed 124987 124988 := rect_one (certify (K:=116) (blocks:=67) (s:=167) (t:=5402) (by decide +kernel) s124987x0_1 p124987x0_3 (by decide +kernel))
private theorem g124987 : Mixed 124988 124991 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s124991x0_1 : Sum (candidate 124991) 1 116 172 := checked (by decide +kernel)
private theorem p124991x0_1 : Sum (page 124991) 0 32 7349 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124991x1_2 : Sum (page 124991) 32 32 (-5961) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124991x2_3 : Sum (page 124991) 64 3 4009 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p124991x1_3 : Sum (page 124991) 32 35 (-1952) := join (a:=32) (n:=32) (m:=3) (z:=(-5961)) (w:=4009) p124991x1_2 p124991x2_3
private theorem p124991x0_3 : Sum (page 124991) 0 67 5397 := join (a:=0) (n:=32) (m:=35) (z:=7349) (w:=(-1952)) p124991x0_1 p124991x1_3
private theorem r124991 : Mixed 124991 124992 := rect_one (certify (K:=116) (blocks:=67) (s:=172) (t:=5397) (by decide +kernel) s124991x0_1 p124991x0_3 (by decide +kernel))
private theorem g124991 : Mixed 124992 125003 := from_sparse (skip_interval (n:=11) (w:=0x8120818809de0401808f240) (by decide +kernel))
private theorem s125003x0_1 : Sum (candidate 125003) 1 116 152 := checked (by decide +kernel)
private theorem p125003x0_1 : Sum (page 125003) 0 32 7338 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125003x1_2 : Sum (page 125003) 32 32 (-5926) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125003x2_3 : Sum (page 125003) 64 3 4005 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125003x1_3 : Sum (page 125003) 32 35 (-1921) := join (a:=32) (n:=32) (m:=3) (z:=(-5926)) (w:=4005) p125003x1_2 p125003x2_3
private theorem p125003x0_3 : Sum (page 125003) 0 67 5417 := join (a:=0) (n:=32) (m:=35) (z:=7338) (w:=(-1921)) p125003x0_1 p125003x1_3
private theorem r125003 : Mixed 125003 125004 := rect_one (certify (K:=116) (blocks:=67) (s:=152) (t:=5417) (by decide +kernel) s125003x0_1 p125003x0_3 (by decide +kernel))
private theorem g125003 : Mixed 125004 125017 := from_sparse (skip_interval (n:=13) (w:=0x80280806044a8085210018080a04) (by decide +kernel))
private theorem s125017x0_1 : Sum (candidate 125017) 1 116 116 := checked (by decide +kernel)
private theorem p125017x0_1 : Sum (page 125017) 0 32 7355 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125017x1_2 : Sum (page 125017) 32 32 (-5906) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125017x2_3 : Sum (page 125017) 64 3 4004 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125017x1_3 : Sum (page 125017) 32 35 (-1902) := join (a:=32) (n:=32) (m:=3) (z:=(-5906)) (w:=4004) p125017x1_2 p125017x2_3
private theorem p125017x0_3 : Sum (page 125017) 0 67 5453 := join (a:=0) (n:=32) (m:=35) (z:=7355) (w:=(-1902)) p125017x0_1 p125017x1_3
private theorem r125017 : Mixed 125017 125018 := rect_one (certify (K:=116) (blocks:=67) (s:=116) (t:=5453) (by decide +kernel) s125017x0_1 p125017x0_3 (by decide +kernel))
private theorem g125017 : Mixed 125018 125029 := from_sparse (skip_interval (n:=11) (w:=0x100e02018803e02068101202) (by decide +kernel))
private theorem s125029x0_1 : Sum (candidate 125029) 1 116 109 := checked (by decide +kernel)
private theorem p125029x0_1 : Sum (page 125029) 0 32 7370 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125029x1_2 : Sum (page 125029) 32 32 (-5916) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125029x2_3 : Sum (page 125029) 64 3 4006 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125029x1_3 : Sum (page 125029) 32 35 (-1910) := join (a:=32) (n:=32) (m:=3) (z:=(-5916)) (w:=4006) p125029x1_2 p125029x2_3
private theorem p125029x0_3 : Sum (page 125029) 0 67 5460 := join (a:=0) (n:=32) (m:=35) (z:=7370) (w:=(-1910)) p125029x0_1 p125029x1_3
private theorem r125029 : Mixed 125029 125030 := rect_one (certify (K:=116) (blocks:=67) (s:=109) (t:=5460) (by decide +kernel) s125029x0_1 p125029x0_3 (by decide +kernel))
private theorem g125029 : Mixed 125030 125053 := from_sparse (skip_interval (n:=23) (w:=0x102e02018201a020281006020384026020d8100a02308200602) (by decide +kernel))
private theorem s125053x0_1 : Sum (candidate 125053) 1 116 119 := checked (by decide +kernel)
private theorem p125053x0_1 : Sum (page 125053) 0 32 7344 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125053x1_2 : Sum (page 125053) 32 32 (-5902) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125053x2_3 : Sum (page 125053) 64 3 4008 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125053x1_3 : Sum (page 125053) 32 35 (-1894) := join (a:=32) (n:=32) (m:=3) (z:=(-5902)) (w:=4008) p125053x1_2 p125053x2_3
private theorem p125053x0_3 : Sum (page 125053) 0 67 5450 := join (a:=0) (n:=32) (m:=35) (z:=7344) (w:=(-1894)) p125053x0_1 p125053x1_3
private theorem r125053 : Mixed 125053 125054 := rect_one (certify (K:=116) (blocks:=67) (s:=119) (t:=5450) (by decide +kernel) s125053x0_1 p125053x0_3 (by decide +kernel))
private theorem g125053 : Mixed 125054 125063 := from_sparse (skip_interval (n:=9) (w:=0x201810160227a001202) (by decide +kernel))
private theorem s125063x0_1 : Sum (candidate 125063) 1 116 112 := checked (by decide +kernel)
private theorem p125063x0_1 : Sum (page 125063) 0 32 7335 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125063x1_2 : Sum (page 125063) 32 32 (-5881) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125063x2_3 : Sum (page 125063) 64 3 4003 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125063x1_3 : Sum (page 125063) 32 35 (-1878) := join (a:=32) (n:=32) (m:=3) (z:=(-5881)) (w:=4003) p125063x1_2 p125063x2_3
private theorem p125063x0_3 : Sum (page 125063) 0 67 5457 := join (a:=0) (n:=32) (m:=35) (z:=7335) (w:=(-1878)) p125063x0_1 p125063x1_3
private theorem r125063 : Mixed 125063 125064 := rect_one (certify (K:=116) (blocks:=67) (s:=112) (t:=5457) (by decide +kernel) s125063x0_1 p125063x0_3 (by decide +kernel))
private theorem g125063 : Mixed 125064 125093 := from_sparse (skip_interval (n:=29) (w:=0x40d80886201580806040380816080180826040c80812105a8080e04018080a08) (by decide +kernel))
private theorem s125093x0_1 : Sum (candidate 125093) 1 116 130 := checked (by decide +kernel)
private theorem p125093x0_1 : Sum (page 125093) 0 32 7343 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125093x1_2 : Sum (page 125093) 32 32 (-5919) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125093x2_3 : Sum (page 125093) 64 3 4015 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p125093x1_3 : Sum (page 125093) 32 35 (-1904) := join (a:=32) (n:=32) (m:=3) (z:=(-5919)) (w:=4015) p125093x1_2 p125093x2_3
private theorem p125093x0_3 : Sum (page 125093) 0 67 5439 := join (a:=0) (n:=32) (m:=35) (z:=7343) (w:=(-1904)) p125093x0_1 p125093x1_3
private theorem r125093 : Mixed 125093 125094 := rect_one (certify (K:=116) (blocks:=67) (s:=130) (t:=5439) (by decide +kernel) s125093x0_1 p125093x0_3 (by decide +kernel))
private theorem g125093 : Mixed 125094 125101 := from_sparse (skip_interval (n:=7) (w:=0x101a02018200a02) (by decide +kernel))
private theorem h0_1 : Mixed 124513 124514 := r124513
private theorem h1_2 : Mixed 124514 124529 := g124513
private theorem h2_3 : Mixed 124529 124530 := r124529
private theorem h1_3 : Mixed 124514 124530 := mixed_join (b:=124529) h1_2 h2_3
private theorem h0_3 : Mixed 124513 124530 := mixed_join (b:=124514) h0_1 h1_3
private theorem h3_4 : Mixed 124530 124541 := g124529
private theorem h4_5 : Mixed 124541 124542 := r124541
private theorem h5_6 : Mixed 124542 124543 := g124541
private theorem h4_6 : Mixed 124541 124543 := mixed_join (b:=124542) h4_5 h5_6
private theorem h3_6 : Mixed 124530 124543 := mixed_join (b:=124541) h3_4 h4_6
private theorem h0_6 : Mixed 124513 124543 := mixed_join (b:=124530) h0_3 h3_6
private theorem h6_7 : Mixed 124543 124544 := r124543
private theorem h7_8 : Mixed 124544 124561 := g124543
private theorem h8_9 : Mixed 124561 124562 := r124561
private theorem h7_9 : Mixed 124544 124562 := mixed_join (b:=124561) h7_8 h8_9
private theorem h6_9 : Mixed 124543 124562 := mixed_join (b:=124544) h6_7 h7_9
private theorem h9_10 : Mixed 124562 124567 := g124561
private theorem h10_11 : Mixed 124567 124568 := r124567
private theorem h11_12 : Mixed 124568 124577 := g124567
private theorem h10_12 : Mixed 124567 124577 := mixed_join (b:=124568) h10_11 h11_12
private theorem h9_12 : Mixed 124562 124577 := mixed_join (b:=124567) h9_10 h10_12
private theorem h6_12 : Mixed 124543 124577 := mixed_join (b:=124562) h6_9 h9_12
private theorem h0_12 : Mixed 124513 124577 := mixed_join (b:=124543) h0_6 h6_12
private theorem h12_13 : Mixed 124577 124578 := r124577
private theorem h13_14 : Mixed 124578 124601 := g124577
private theorem h14_15 : Mixed 124601 124602 := r124601
private theorem h13_15 : Mixed 124578 124602 := mixed_join (b:=124601) h13_14 h14_15
private theorem h12_15 : Mixed 124577 124602 := mixed_join (b:=124578) h12_13 h13_15
private theorem h15_16 : Mixed 124602 124609 := g124601
private theorem h16_17 : Mixed 124609 124610 := r124609
private theorem h17_18 : Mixed 124610 124633 := g124609
private theorem h16_18 : Mixed 124609 124633 := mixed_join (b:=124610) h16_17 h17_18
private theorem h15_18 : Mixed 124602 124633 := mixed_join (b:=124609) h15_16 h16_18
private theorem h12_18 : Mixed 124577 124633 := mixed_join (b:=124602) h12_15 h15_18
private theorem h18_19 : Mixed 124633 124634 := r124633
private theorem h19_20 : Mixed 124634 124643 := g124633
private theorem h20_21 : Mixed 124643 124644 := r124643
private theorem h19_21 : Mixed 124634 124644 := mixed_join (b:=124643) h19_20 h20_21
private theorem h18_21 : Mixed 124633 124644 := mixed_join (b:=124634) h18_19 h19_21
private theorem h21_22 : Mixed 124644 124669 := g124643
private theorem h22_23 : Mixed 124669 124670 := r124669
private theorem h23_24 : Mixed 124670 124673 := g124669
private theorem h22_24 : Mixed 124669 124673 := mixed_join (b:=124670) h22_23 h23_24
private theorem h21_24 : Mixed 124644 124673 := mixed_join (b:=124669) h21_22 h22_24
private theorem h18_24 : Mixed 124633 124673 := mixed_join (b:=124644) h18_21 h21_24
private theorem h12_24 : Mixed 124577 124673 := mixed_join (b:=124633) h12_18 h18_24
private theorem h0_24 : Mixed 124513 124673 := mixed_join (b:=124577) h0_12 h12_24
private theorem h24_25 : Mixed 124673 124674 := r124673
private theorem h25_26 : Mixed 124674 124679 := g124673
private theorem h26_27 : Mixed 124679 124680 := r124679
private theorem h25_27 : Mixed 124674 124680 := mixed_join (b:=124679) h25_26 h26_27
private theorem h24_27 : Mixed 124673 124680 := mixed_join (b:=124674) h24_25 h25_27
private theorem h27_28 : Mixed 124680 124693 := g124679
private theorem h28_29 : Mixed 124693 124694 := r124693
private theorem h29_30 : Mixed 124694 124699 := g124693
private theorem h28_30 : Mixed 124693 124699 := mixed_join (b:=124694) h28_29 h29_30
private theorem h27_30 : Mixed 124680 124699 := mixed_join (b:=124693) h27_28 h28_30
private theorem h24_30 : Mixed 124673 124699 := mixed_join (b:=124680) h24_27 h27_30
private theorem h30_31 : Mixed 124699 124700 := r124699
private theorem h31_32 : Mixed 124700 124703 := g124699
private theorem h32_33 : Mixed 124703 124704 := r124703
private theorem h31_33 : Mixed 124700 124704 := mixed_join (b:=124703) h31_32 h32_33
private theorem h30_33 : Mixed 124699 124704 := mixed_join (b:=124700) h30_31 h31_33
private theorem h33_34 : Mixed 124704 124717 := g124703
private theorem h34_35 : Mixed 124717 124718 := r124717
private theorem h35_36 : Mixed 124718 124721 := g124717
private theorem h34_36 : Mixed 124717 124721 := mixed_join (b:=124718) h34_35 h35_36
private theorem h33_36 : Mixed 124704 124721 := mixed_join (b:=124717) h33_34 h34_36
private theorem h30_36 : Mixed 124699 124721 := mixed_join (b:=124704) h30_33 h33_36
private theorem h24_36 : Mixed 124673 124721 := mixed_join (b:=124699) h24_30 h30_36
private theorem h36_37 : Mixed 124721 124722 := r124721
private theorem h37_38 : Mixed 124722 124739 := g124721
private theorem h38_39 : Mixed 124739 124740 := r124739
private theorem h37_39 : Mixed 124722 124740 := mixed_join (b:=124739) h37_38 h38_39
private theorem h36_39 : Mixed 124721 124740 := mixed_join (b:=124722) h36_37 h37_39
private theorem h39_40 : Mixed 124740 124753 := g124739
private theorem h40_41 : Mixed 124753 124754 := r124753
private theorem h41_42 : Mixed 124754 124759 := g124753
private theorem h40_42 : Mixed 124753 124759 := mixed_join (b:=124754) h40_41 h41_42
private theorem h39_42 : Mixed 124740 124759 := mixed_join (b:=124753) h39_40 h40_42
private theorem h36_42 : Mixed 124721 124759 := mixed_join (b:=124740) h36_39 h39_42
private theorem h42_43 : Mixed 124759 124760 := r124759
private theorem h43_44 : Mixed 124760 124769 := g124759
private theorem h44_45 : Mixed 124769 124770 := r124769
private theorem h43_45 : Mixed 124760 124770 := mixed_join (b:=124769) h43_44 h44_45
private theorem h42_45 : Mixed 124759 124770 := mixed_join (b:=124760) h42_43 h43_45
private theorem h45_46 : Mixed 124770 124771 := g124769
private theorem h46_47 : Mixed 124771 124772 := r124771
private theorem h47_48 : Mixed 124772 124777 := g124771
private theorem h46_48 : Mixed 124771 124777 := mixed_join (b:=124772) h46_47 h47_48
private theorem h45_48 : Mixed 124770 124777 := mixed_join (b:=124771) h45_46 h46_48
private theorem h42_48 : Mixed 124759 124777 := mixed_join (b:=124770) h42_45 h45_48
private theorem h36_48 : Mixed 124721 124777 := mixed_join (b:=124759) h36_42 h42_48
private theorem h24_48 : Mixed 124673 124777 := mixed_join (b:=124721) h24_36 h36_48
private theorem h0_48 : Mixed 124513 124777 := mixed_join (b:=124673) h0_24 h24_48
private theorem h48_49 : Mixed 124777 124778 := r124777
private theorem h49_50 : Mixed 124778 124781 := g124777
private theorem h50_51 : Mixed 124781 124782 := r124781
private theorem h49_51 : Mixed 124778 124782 := mixed_join (b:=124781) h49_50 h50_51
private theorem h48_51 : Mixed 124777 124782 := mixed_join (b:=124778) h48_49 h49_51
private theorem h51_52 : Mixed 124782 124783 := g124781
private theorem h52_53 : Mixed 124783 124784 := r124783
private theorem h53_54 : Mixed 124784 124793 := g124783
private theorem h52_54 : Mixed 124783 124793 := mixed_join (b:=124784) h52_53 h53_54
private theorem h51_54 : Mixed 124782 124793 := mixed_join (b:=124783) h51_52 h52_54
private theorem h48_54 : Mixed 124777 124793 := mixed_join (b:=124782) h48_51 h51_54
private theorem h54_55 : Mixed 124793 124794 := r124793
private theorem h55_56 : Mixed 124794 124799 := g124793
private theorem h56_57 : Mixed 124799 124800 := r124799
private theorem h55_57 : Mixed 124794 124800 := mixed_join (b:=124799) h55_56 h56_57
private theorem h54_57 : Mixed 124793 124800 := mixed_join (b:=124794) h54_55 h55_57
private theorem h57_58 : Mixed 124800 124819 := g124799
private theorem h58_59 : Mixed 124819 124820 := r124819
private theorem h59_60 : Mixed 124820 124823 := g124819
private theorem h58_60 : Mixed 124819 124823 := mixed_join (b:=124820) h58_59 h59_60
private theorem h57_60 : Mixed 124800 124823 := mixed_join (b:=124819) h57_58 h58_60
private theorem h54_60 : Mixed 124793 124823 := mixed_join (b:=124800) h54_57 h57_60
private theorem h48_60 : Mixed 124777 124823 := mixed_join (b:=124793) h48_54 h54_60
private theorem h60_61 : Mixed 124823 124824 := r124823
private theorem h61_62 : Mixed 124824 124847 := g124823
private theorem h62_63 : Mixed 124847 124848 := r124847
private theorem h61_63 : Mixed 124824 124848 := mixed_join (b:=124847) h61_62 h62_63
private theorem h60_63 : Mixed 124823 124848 := mixed_join (b:=124824) h60_61 h61_63
private theorem h63_64 : Mixed 124848 124853 := g124847
private theorem h64_65 : Mixed 124853 124854 := r124853
private theorem h65_66 : Mixed 124854 124897 := g124853
private theorem h64_66 : Mixed 124853 124897 := mixed_join (b:=124854) h64_65 h65_66
private theorem h63_66 : Mixed 124848 124897 := mixed_join (b:=124853) h63_64 h64_66
private theorem h60_66 : Mixed 124823 124897 := mixed_join (b:=124848) h60_63 h63_66
private theorem h66_67 : Mixed 124897 124898 := r124897
private theorem h67_68 : Mixed 124898 124907 := g124897
private theorem h68_69 : Mixed 124907 124908 := r124907
private theorem h67_69 : Mixed 124898 124908 := mixed_join (b:=124907) h67_68 h68_69
private theorem h66_69 : Mixed 124897 124908 := mixed_join (b:=124898) h66_67 h67_69
private theorem h69_70 : Mixed 124908 124909 := g124907
private theorem h70_71 : Mixed 124909 124910 := r124909
private theorem h71_72 : Mixed 124910 124919 := g124909
private theorem h70_72 : Mixed 124909 124919 := mixed_join (b:=124910) h70_71 h71_72
private theorem h69_72 : Mixed 124908 124919 := mixed_join (b:=124909) h69_70 h70_72
private theorem h66_72 : Mixed 124897 124919 := mixed_join (b:=124908) h66_69 h69_72
private theorem h60_72 : Mixed 124823 124919 := mixed_join (b:=124897) h60_66 h66_72
private theorem h48_72 : Mixed 124777 124919 := mixed_join (b:=124823) h48_60 h60_72
private theorem h72_73 : Mixed 124919 124920 := r124919
private theorem h73_74 : Mixed 124920 124951 := g124919
private theorem h74_75 : Mixed 124951 124952 := r124951
private theorem h73_75 : Mixed 124920 124952 := mixed_join (b:=124951) h73_74 h74_75
private theorem h72_75 : Mixed 124919 124952 := mixed_join (b:=124920) h72_73 h73_75
private theorem h75_76 : Mixed 124952 124979 := g124951
private theorem h76_77 : Mixed 124979 124980 := r124979
private theorem h77_78 : Mixed 124980 124981 := g124979
private theorem h76_78 : Mixed 124979 124981 := mixed_join (b:=124980) h76_77 h77_78
private theorem h75_78 : Mixed 124952 124981 := mixed_join (b:=124979) h75_76 h76_78
private theorem h72_78 : Mixed 124919 124981 := mixed_join (b:=124952) h72_75 h75_78
private theorem h78_79 : Mixed 124981 124982 := r124981
private theorem h79_80 : Mixed 124982 124987 := g124981
private theorem h80_81 : Mixed 124987 124988 := r124987
private theorem h79_81 : Mixed 124982 124988 := mixed_join (b:=124987) h79_80 h80_81
private theorem h78_81 : Mixed 124981 124988 := mixed_join (b:=124982) h78_79 h79_81
private theorem h81_82 : Mixed 124988 124991 := g124987
private theorem h82_83 : Mixed 124991 124992 := r124991
private theorem h83_84 : Mixed 124992 125003 := g124991
private theorem h82_84 : Mixed 124991 125003 := mixed_join (b:=124992) h82_83 h83_84
private theorem h81_84 : Mixed 124988 125003 := mixed_join (b:=124991) h81_82 h82_84
private theorem h78_84 : Mixed 124981 125003 := mixed_join (b:=124988) h78_81 h81_84
private theorem h72_84 : Mixed 124919 125003 := mixed_join (b:=124981) h72_78 h78_84
private theorem h84_85 : Mixed 125003 125004 := r125003
private theorem h85_86 : Mixed 125004 125017 := g125003
private theorem h86_87 : Mixed 125017 125018 := r125017
private theorem h85_87 : Mixed 125004 125018 := mixed_join (b:=125017) h85_86 h86_87
private theorem h84_87 : Mixed 125003 125018 := mixed_join (b:=125004) h84_85 h85_87
private theorem h87_88 : Mixed 125018 125029 := g125017
private theorem h88_89 : Mixed 125029 125030 := r125029
private theorem h89_90 : Mixed 125030 125053 := g125029
private theorem h88_90 : Mixed 125029 125053 := mixed_join (b:=125030) h88_89 h89_90
private theorem h87_90 : Mixed 125018 125053 := mixed_join (b:=125029) h87_88 h88_90
private theorem h84_90 : Mixed 125003 125053 := mixed_join (b:=125018) h84_87 h87_90
private theorem h90_91 : Mixed 125053 125054 := r125053
private theorem h91_92 : Mixed 125054 125063 := g125053
private theorem h92_93 : Mixed 125063 125064 := r125063
private theorem h91_93 : Mixed 125054 125064 := mixed_join (b:=125063) h91_92 h92_93
private theorem h90_93 : Mixed 125053 125064 := mixed_join (b:=125054) h90_91 h91_93
private theorem h93_94 : Mixed 125064 125093 := g125063
private theorem h94_95 : Mixed 125093 125094 := r125093
private theorem h95_96 : Mixed 125094 125101 := g125093
private theorem h94_96 : Mixed 125093 125101 := mixed_join (b:=125094) h94_95 h95_96
private theorem h93_96 : Mixed 125064 125101 := mixed_join (b:=125093) h93_94 h94_96
private theorem h90_96 : Mixed 125053 125101 := mixed_join (b:=125064) h90_93 h93_96
private theorem h84_96 : Mixed 125003 125101 := mixed_join (b:=125053) h84_90 h90_96
private theorem h72_96 : Mixed 124919 125101 := mixed_join (b:=125003) h72_84 h84_96
private theorem h48_96 : Mixed 124777 125101 := mixed_join (b:=124919) h48_72 h72_96
private theorem h0_96 : Mixed 124513 125101 := mixed_join (b:=124777) h0_48 h48_96
public theorem rows : Mixed 124513 125101 := h0_96
end ButheNumeric.Rect.RectGroup246
