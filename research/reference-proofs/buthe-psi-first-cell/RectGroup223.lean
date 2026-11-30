module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup223
private theorem s111731x0_1 : Sum (candidate 111731) 1 123 (-256) := checked (by decide +kernel)
private theorem p111731x0_1 : Sum (page 111731) 0 32 8254 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111731x1_2 : Sum (page 111731) 32 32 (-6606) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111731x2_3 : Sum (page 111731) 64 7 3037 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111731x1_3 : Sum (page 111731) 32 39 (-3569) := join (a:=32) (n:=32) (m:=7) (z:=(-6606)) (w:=3037) p111731x1_2 p111731x2_3
private theorem p111731x0_3 : Sum (page 111731) 0 71 4685 := join (a:=0) (n:=32) (m:=39) (z:=8254) (w:=(-3569)) p111731x0_1 p111731x1_3
private theorem r111731 : Mixed 111731 111732 := rect_one (certify (K:=123) (blocks:=71) (s:=(-256)) (t:=4685) (by decide +kernel) s111731x0_1 p111731x0_3 (by decide +kernel))
private theorem g111731 : Mixed 111732 111733 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s111733x0_1 : Sum (candidate 111733) 1 123 (-258) := checked (by decide +kernel)
private theorem p111733x0_1 : Sum (page 111733) 0 32 8256 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111733x1_2 : Sum (page 111733) 32 32 (-6608) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111733x2_3 : Sum (page 111733) 64 7 3039 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111733x1_3 : Sum (page 111733) 32 39 (-3569) := join (a:=32) (n:=32) (m:=7) (z:=(-6608)) (w:=3039) p111733x1_2 p111733x2_3
private theorem p111733x0_3 : Sum (page 111733) 0 71 4687 := join (a:=0) (n:=32) (m:=39) (z:=8256) (w:=(-3569)) p111733x0_1 p111733x1_3
private theorem r111733 : Mixed 111733 111734 := rect_one (certify (K:=123) (blocks:=71) (s:=(-258)) (t:=4687) (by decide +kernel) s111733x0_1 p111733x0_3 (by decide +kernel))
private theorem g111733 : Mixed 111734 111751 := from_sparse (skip_interval (n:=17) (w:=0x205810060202a0106020181026020e8201202) (by decide +kernel))
private theorem s111751x0_1 : Sum (candidate 111751) 1 123 (-229) := checked (by decide +kernel)
private theorem p111751x0_1 : Sum (page 111751) 0 32 8267 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111751x1_2 : Sum (page 111751) 32 32 (-6644) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111751x2_3 : Sum (page 111751) 64 7 3035 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111751x1_3 : Sum (page 111751) 32 39 (-3609) := join (a:=32) (n:=32) (m:=7) (z:=(-6644)) (w:=3035) p111751x1_2 p111751x2_3
private theorem p111751x0_3 : Sum (page 111751) 0 71 4658 := join (a:=0) (n:=32) (m:=39) (z:=8267) (w:=(-3609)) p111751x0_1 p111751x1_3
private theorem r111751 : Mixed 111751 111752 := rect_one (certify (K:=123) (blocks:=71) (s:=(-229)) (t:=4658) (by decide +kernel) s111751x0_1 p111751x0_3 (by decide +kernel))
private theorem g111751 : Mixed 111752 111767 := from_sparse (skip_interval (n:=15) (w:=0x80604248081a10018082e04028083608) (by decide +kernel))
private theorem s111767x0_1 : Sum (candidate 111767) 1 123 (-217) := checked (by decide +kernel)
private theorem p111767x0_1 : Sum (page 111767) 0 32 8265 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111767x1_2 : Sum (page 111767) 32 32 (-6649) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111767x2_3 : Sum (page 111767) 64 7 3030 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111767x1_3 : Sum (page 111767) 32 39 (-3619) := join (a:=32) (n:=32) (m:=7) (z:=(-6649)) (w:=3030) p111767x1_2 p111767x2_3
private theorem p111767x0_3 : Sum (page 111767) 0 71 4646 := join (a:=0) (n:=32) (m:=39) (z:=8265) (w:=(-3619)) p111767x0_1 p111767x1_3
private theorem r111767 : Mixed 111767 111768 := rect_one (certify (K:=123) (blocks:=71) (s:=(-217)) (t:=4646) (by decide +kernel) s111767x0_1 p111767x0_3 (by decide +kernel))
private theorem g111767 : Mixed 111768 111773 := from_sparse (skip_interval (n:=5) (w:=0x4048086208) (by decide +kernel))
private theorem s111773x0_1 : Sum (candidate 111773) 1 123 (-208) := checked (by decide +kernel)
private theorem p111773x0_1 : Sum (page 111773) 0 32 8257 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111773x1_2 : Sum (page 111773) 32 32 (-6650) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111773x2_3 : Sum (page 111773) 64 7 3030 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111773x1_3 : Sum (page 111773) 32 39 (-3620) := join (a:=32) (n:=32) (m:=7) (z:=(-6650)) (w:=3030) p111773x1_2 p111773x2_3
private theorem p111773x0_3 : Sum (page 111773) 0 71 4637 := join (a:=0) (n:=32) (m:=39) (z:=8257) (w:=(-3620)) p111773x0_1 p111773x1_3
private theorem r111773 : Mixed 111773 111774 := rect_one (certify (K:=123) (blocks:=71) (s:=(-208)) (t:=4637) (by decide +kernel) s111773x0_1 p111773x0_3 (by decide +kernel))
private theorem g111773 : Mixed 111774 111779 := from_sparse (skip_interval (n:=5) (w:=0x2018803202) (by decide +kernel))
private theorem s111779x0_1 : Sum (candidate 111779) 1 123 (-206) := checked (by decide +kernel)
private theorem p111779x0_1 : Sum (page 111779) 0 32 8256 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111779x1_2 : Sum (page 111779) 32 32 (-6649) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111779x2_3 : Sum (page 111779) 64 7 3028 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111779x1_3 : Sum (page 111779) 32 39 (-3621) := join (a:=32) (n:=32) (m:=7) (z:=(-6649)) (w:=3028) p111779x1_2 p111779x2_3
private theorem p111779x0_3 : Sum (page 111779) 0 71 4635 := join (a:=0) (n:=32) (m:=39) (z:=8256) (w:=(-3621)) p111779x0_1 p111779x1_3
private theorem r111779 : Mixed 111779 111780 := rect_one (certify (K:=123) (blocks:=71) (s:=(-206)) (t:=4635) (by decide +kernel) s111779x0_1 p111779x0_3 (by decide +kernel))
private theorem g111779 : Mixed 111780 111781 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s111781x0_1 : Sum (candidate 111781) 1 123 (-199) := checked (by decide +kernel)
private theorem p111781x0_1 : Sum (page 111781) 0 32 8250 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111781x1_2 : Sum (page 111781) 32 32 (-6646) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111781x2_3 : Sum (page 111781) 64 7 3024 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111781x1_3 : Sum (page 111781) 32 39 (-3622) := join (a:=32) (n:=32) (m:=7) (z:=(-6646)) (w:=3024) p111781x1_2 p111781x2_3
private theorem p111781x0_3 : Sum (page 111781) 0 71 4628 := join (a:=0) (n:=32) (m:=39) (z:=8250) (w:=(-3622)) p111781x0_1 p111781x1_3
private theorem r111781 : Mixed 111781 111782 := rect_one (certify (K:=123) (blocks:=71) (s:=(-199)) (t:=4628) (by decide +kernel) s111781x0_1 p111781x0_3 (by decide +kernel))
private theorem g111781 : Mixed 111782 111791 := from_sparse (skip_interval (n:=9) (w:=0x2048101a02028200602) (by decide +kernel))
private theorem s111791x0_1 : Sum (candidate 111791) 1 123 (-191) := checked (by decide +kernel)
private theorem p111791x0_1 : Sum (page 111791) 0 32 8230 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111791x1_2 : Sum (page 111791) 32 32 (-6636) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111791x2_3 : Sum (page 111791) 64 7 3026 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111791x1_3 : Sum (page 111791) 32 39 (-3610) := join (a:=32) (n:=32) (m:=7) (z:=(-6636)) (w:=3026) p111791x1_2 p111791x2_3
private theorem p111791x0_3 : Sum (page 111791) 0 71 4620 := join (a:=0) (n:=32) (m:=39) (z:=8230) (w:=(-3610)) p111791x0_1 p111791x1_3
private theorem r111791 : Mixed 111791 111792 := rect_one (certify (K:=123) (blocks:=71) (s:=(-191)) (t:=4620) (by decide +kernel) s111791x0_1 p111791x0_3 (by decide +kernel))
private theorem g111791 : Mixed 111792 111799 := from_sparse (skip_interval (n:=7) (w:=0x80e04018081610) (by decide +kernel))
private theorem s111799x0_1 : Sum (candidate 111799) 1 123 (-182) := checked (by decide +kernel)
private theorem p111799x0_1 : Sum (page 111799) 0 32 8239 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111799x1_2 : Sum (page 111799) 32 32 (-6654) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111799x2_3 : Sum (page 111799) 64 7 3026 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111799x1_3 : Sum (page 111799) 32 39 (-3628) := join (a:=32) (n:=32) (m:=7) (z:=(-6654)) (w:=3026) p111799x1_2 p111799x2_3
private theorem p111799x0_3 : Sum (page 111799) 0 71 4611 := join (a:=0) (n:=32) (m:=39) (z:=8239) (w:=(-3628)) p111799x0_1 p111799x1_3
private theorem r111799 : Mixed 111799 111800 := rect_one (certify (K:=123) (blocks:=71) (s:=(-182)) (t:=4611) (by decide +kernel) s111799x0_1 p111799x0_3 (by decide +kernel))
private theorem g111799 : Mixed 111800 111821 := from_sparse (skip_interval (n:=21) (w:=0x4018083e080280806040380822400d8080a040b8080608) (by decide +kernel))
private theorem s111821x0_1 : Sum (candidate 111821) 1 123 (-156) := checked (by decide +kernel)
private theorem p111821x0_1 : Sum (page 111821) 0 32 8243 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111821x1_2 : Sum (page 111821) 32 32 (-6689) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111821x2_3 : Sum (page 111821) 64 7 3031 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111821x1_3 : Sum (page 111821) 32 39 (-3658) := join (a:=32) (n:=32) (m:=7) (z:=(-6689)) (w:=3031) p111821x1_2 p111821x2_3
private theorem p111821x0_3 : Sum (page 111821) 0 71 4585 := join (a:=0) (n:=32) (m:=39) (z:=8243) (w:=(-3658)) p111821x0_1 p111821x1_3
private theorem r111821 : Mixed 111821 111822 := rect_one (certify (K:=123) (blocks:=71) (s:=(-156)) (t:=4585) (by decide +kernel) s111821x0_1 p111821x0_3 (by decide +kernel))
private theorem g111821 : Mixed 111822 111827 := from_sparse (skip_interval (n:=5) (w:=0x2048408602) (by decide +kernel))
private theorem s111827x0_1 : Sum (candidate 111827) 1 122 (-198) := checked (by decide +kernel)
private theorem p111827x0_1 : Sum (page 111827) 0 32 8250 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111827x1_2 : Sum (page 111827) 32 32 (-6682) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111827x2_3 : Sum (page 111827) 64 7 3023 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111827x1_3 : Sum (page 111827) 32 39 (-3659) := join (a:=32) (n:=32) (m:=7) (z:=(-6682)) (w:=3023) p111827x1_2 p111827x2_3
private theorem p111827x0_3 : Sum (page 111827) 0 71 4591 := join (a:=0) (n:=32) (m:=39) (z:=8250) (w:=(-3659)) p111827x0_1 p111827x1_3
private theorem r111827 : Mixed 111827 111828 := rect_one (certify (K:=122) (blocks:=71) (s:=(-198)) (t:=4591) (by decide +kernel) s111827x0_1 p111827x0_3 (by decide +kernel))
private theorem g111827 : Mixed 111828 111829 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s111829x0_1 : Sum (candidate 111829) 1 122 (-201) := checked (by decide +kernel)
private theorem p111829x0_1 : Sum (page 111829) 0 32 8239 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111829x1_2 : Sum (page 111829) 32 32 (-6670) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111829x2_3 : Sum (page 111829) 64 7 3025 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111829x1_3 : Sum (page 111829) 32 39 (-3645) := join (a:=32) (n:=32) (m:=7) (z:=(-6670)) (w:=3025) p111829x1_2 p111829x2_3
private theorem p111829x0_3 : Sum (page 111829) 0 71 4594 := join (a:=0) (n:=32) (m:=39) (z:=8239) (w:=(-3645)) p111829x0_1 p111829x1_3
private theorem r111829 : Mixed 111829 111830 := rect_one (certify (K:=122) (blocks:=71) (s:=(-201)) (t:=4594) (by decide +kernel) s111829x0_1 p111829x0_3 (by decide +kernel))
private theorem g111829 : Mixed 111830 111833 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s111833x0_1 : Sum (candidate 111833) 1 122 (-211) := checked (by decide +kernel)
private theorem p111833x0_1 : Sum (page 111833) 0 32 8236 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111833x1_2 : Sum (page 111833) 32 32 (-6656) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111833x2_3 : Sum (page 111833) 64 7 3024 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111833x1_3 : Sum (page 111833) 32 39 (-3632) := join (a:=32) (n:=32) (m:=7) (z:=(-6656)) (w:=3024) p111833x1_2 p111833x2_3
private theorem p111833x0_3 : Sum (page 111833) 0 71 4604 := join (a:=0) (n:=32) (m:=39) (z:=8236) (w:=(-3632)) p111833x0_1 p111833x1_3
private theorem r111833 : Mixed 111833 111834 := rect_one (certify (K:=122) (blocks:=71) (s:=(-211)) (t:=4604) (by decide +kernel) s111833x0_1 p111833x0_3 (by decide +kernel))
private theorem g111833 : Mixed 111834 111847 := from_sparse (skip_interval (n:=13) (w:=0x2028101202308800e02018100a02) (by decide +kernel))
private theorem s111847x0_1 : Sum (candidate 111847) 1 122 (-212) := checked (by decide +kernel)
private theorem p111847x0_1 : Sum (page 111847) 0 32 8209 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111847x1_2 : Sum (page 111847) 32 32 (-6627) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111847x2_3 : Sum (page 111847) 64 7 3023 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111847x1_3 : Sum (page 111847) 32 39 (-3604) := join (a:=32) (n:=32) (m:=7) (z:=(-6627)) (w:=3023) p111847x1_2 p111847x2_3
private theorem p111847x0_3 : Sum (page 111847) 0 71 4605 := join (a:=0) (n:=32) (m:=39) (z:=8209) (w:=(-3604)) p111847x0_1 p111847x1_3
private theorem r111847 : Mixed 111847 111848 := rect_one (certify (K:=122) (blocks:=71) (s:=(-212)) (t:=4605) (by decide +kernel) s111847x0_1 p111847x0_3 (by decide +kernel))
private theorem g111847 : Mixed 111848 111857 := from_sparse (skip_interval (n:=9) (w:=0x10018080e04128080608) (by decide +kernel))
private theorem s111857x0_1 : Sum (candidate 111857) 1 122 (-214) := checked (by decide +kernel)
private theorem p111857x0_1 : Sum (page 111857) 0 32 8182 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111857x1_2 : Sum (page 111857) 32 32 (-6598) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111857x2_3 : Sum (page 111857) 64 7 3023 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111857x1_3 : Sum (page 111857) 32 39 (-3575) := join (a:=32) (n:=32) (m:=7) (z:=(-6598)) (w:=3023) p111857x1_2 p111857x2_3
private theorem p111857x0_3 : Sum (page 111857) 0 71 4607 := join (a:=0) (n:=32) (m:=39) (z:=8182) (w:=(-3575)) p111857x0_1 p111857x1_3
private theorem r111857 : Mixed 111857 111858 := rect_one (certify (K:=122) (blocks:=71) (s:=(-214)) (t:=4607) (by decide +kernel) s111857x0_1 p111857x0_3 (by decide +kernel))
private theorem g111857 : Mixed 111858 111863 := from_sparse (skip_interval (n:=5) (w:=0x2288101602) (by decide +kernel))
private theorem s111863x0_1 : Sum (candidate 111863) 1 122 (-209) := checked (by decide +kernel)
private theorem p111863x0_1 : Sum (page 111863) 0 32 8172 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111863x1_2 : Sum (page 111863) 32 32 (-6600) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111863x2_3 : Sum (page 111863) 64 7 3030 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111863x1_3 : Sum (page 111863) 32 39 (-3570) := join (a:=32) (n:=32) (m:=7) (z:=(-6600)) (w:=3030) p111863x1_2 p111863x2_3
private theorem p111863x0_3 : Sum (page 111863) 0 71 4602 := join (a:=0) (n:=32) (m:=39) (z:=8172) (w:=(-3570)) p111863x0_1 p111863x1_3
private theorem r111863 : Mixed 111863 111864 := rect_one (certify (K:=122) (blocks:=71) (s:=(-209)) (t:=4602) (by decide +kernel) s111863x0_1 p111863x0_3 (by decide +kernel))
private theorem g111863 : Mixed 111864 111869 := from_sparse (skip_interval (n:=5) (w:=0x4018080a08) (by decide +kernel))
private theorem s111869x0_1 : Sum (candidate 111869) 1 122 (-227) := checked (by decide +kernel)
private theorem p111869x0_1 : Sum (page 111869) 0 32 8199 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111869x1_2 : Sum (page 111869) 32 32 (-6614) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111869x2_3 : Sum (page 111869) 64 7 3035 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111869x1_3 : Sum (page 111869) 32 39 (-3579) := join (a:=32) (n:=32) (m:=7) (z:=(-6614)) (w:=3035) p111869x1_2 p111869x2_3
private theorem p111869x0_3 : Sum (page 111869) 0 71 4620 := join (a:=0) (n:=32) (m:=39) (z:=8199) (w:=(-3579)) p111869x0_1 p111869x1_3
private theorem r111869 : Mixed 111869 111870 := rect_one (certify (K:=122) (blocks:=71) (s:=(-227)) (t:=4620) (by decide +kernel) s111869x0_1 p111869x0_3 (by decide +kernel))
private theorem g111869 : Mixed 111870 111871 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s111871x0_1 : Sum (candidate 111871) 1 122 (-223) := checked (by decide +kernel)
private theorem p111871x0_1 : Sum (page 111871) 0 32 8199 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111871x1_2 : Sum (page 111871) 32 32 (-6615) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111871x2_3 : Sum (page 111871) 64 7 3032 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111871x1_3 : Sum (page 111871) 32 39 (-3583) := join (a:=32) (n:=32) (m:=7) (z:=(-6615)) (w:=3032) p111871x1_2 p111871x2_3
private theorem p111871x0_3 : Sum (page 111871) 0 71 4616 := join (a:=0) (n:=32) (m:=39) (z:=8199) (w:=(-3583)) p111871x0_1 p111871x1_3
private theorem r111871 : Mixed 111871 111872 := rect_one (certify (K:=122) (blocks:=71) (s:=(-223)) (t:=4616) (by decide +kernel) s111871x0_1 p111871x0_3 (by decide +kernel))
private theorem g111871 : Mixed 111872 111893 := from_sparse (skip_interval (n:=21) (w:=0x40180852103f80806041a8080e08048082204598080700) (by decide +kernel))
private theorem s111893x0_1 : Sum (candidate 111893) 1 122 (-207) := checked (by decide +kernel)
private theorem p111893x0_1 : Sum (page 111893) 0 32 8176 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111893x1_2 : Sum (page 111893) 32 32 (-6610) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111893x2_3 : Sum (page 111893) 64 7 3034 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111893x1_3 : Sum (page 111893) 32 39 (-3576) := join (a:=32) (n:=32) (m:=7) (z:=(-6610)) (w:=3034) p111893x1_2 p111893x2_3
private theorem p111893x0_3 : Sum (page 111893) 0 71 4600 := join (a:=0) (n:=32) (m:=39) (z:=8176) (w:=(-3576)) p111893x0_1 p111893x1_3
private theorem r111893 : Mixed 111893 111894 := rect_one (certify (K:=122) (blocks:=71) (s:=(-207)) (t:=4600) (by decide +kernel) s111893x0_1 p111893x0_3 (by decide +kernel))
private theorem g111893 : Mixed 111894 111913 := from_sparse (skip_interval (n:=19) (w:=0x202202018105e020288006029e8112a02048200a02) (by decide +kernel))
private theorem s111913x0_1 : Sum (candidate 111913) 1 122 (-216) := checked (by decide +kernel)
private theorem p111913x0_1 : Sum (page 111913) 0 32 8179 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111913x1_2 : Sum (page 111913) 32 32 (-6618) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111913x2_3 : Sum (page 111913) 64 7 3048 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111913x1_3 : Sum (page 111913) 32 39 (-3570) := join (a:=32) (n:=32) (m:=7) (z:=(-6618)) (w:=3048) p111913x1_2 p111913x2_3
private theorem p111913x0_3 : Sum (page 111913) 0 71 4609 := join (a:=0) (n:=32) (m:=39) (z:=8179) (w:=(-3570)) p111913x0_1 p111913x1_3
private theorem r111913 : Mixed 111913 111914 := rect_one (certify (K:=122) (blocks:=71) (s:=(-216)) (t:=4609) (by decide +kernel) s111913x0_1 p111913x0_3 (by decide +kernel))
private theorem g111913 : Mixed 111914 111919 := from_sparse (skip_interval (n:=5) (w:=0x2068103602) (by decide +kernel))
private theorem s111919x0_1 : Sum (candidate 111919) 1 122 (-229) := checked (by decide +kernel)
private theorem p111919x0_1 : Sum (page 111919) 0 32 8182 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111919x1_2 : Sum (page 111919) 32 32 (-6616) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111919x2_3 : Sum (page 111919) 64 7 3056 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111919x1_3 : Sum (page 111919) 32 39 (-3560) := join (a:=32) (n:=32) (m:=7) (z:=(-6616)) (w:=3056) p111919x1_2 p111919x2_3
private theorem p111919x0_3 : Sum (page 111919) 0 71 4622 := join (a:=0) (n:=32) (m:=39) (z:=8182) (w:=(-3560)) p111919x0_1 p111919x1_3
private theorem r111919 : Mixed 111919 111920 := rect_one (certify (K:=122) (blocks:=71) (s:=(-229)) (t:=4622) (by decide +kernel) s111919x0_1 p111919x0_3 (by decide +kernel))
private theorem g111919 : Mixed 111920 111949 := from_sparse (skip_interval (n:=29) (w:=0x4058080608068082e04018080e40028081204568082608018083204038080610) (by decide +kernel))
private theorem s111949x0_1 : Sum (candidate 111949) 1 122 (-203) := checked (by decide +kernel)
private theorem p111949x0_1 : Sum (page 111949) 0 32 8187 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111949x1_2 : Sum (page 111949) 32 32 (-6633) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111949x2_3 : Sum (page 111949) 64 7 3042 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111949x1_3 : Sum (page 111949) 32 39 (-3591) := join (a:=32) (n:=32) (m:=7) (z:=(-6633)) (w:=3042) p111949x1_2 p111949x2_3
private theorem p111949x0_3 : Sum (page 111949) 0 71 4596 := join (a:=0) (n:=32) (m:=39) (z:=8187) (w:=(-3591)) p111949x0_1 p111949x1_3
private theorem r111949 : Mixed 111949 111950 := rect_one (certify (K:=122) (blocks:=71) (s:=(-203)) (t:=4596) (by decide +kernel) s111949x0_1 p111949x0_3 (by decide +kernel))
private theorem g111949 : Mixed 111950 111953 := from_sparse (skip_interval (n:=3) (w:=0x401202) (by decide +kernel))
private theorem s111953x0_1 : Sum (candidate 111953) 1 122 (-209) := checked (by decide +kernel)
private theorem p111953x0_1 : Sum (page 111953) 0 32 8188 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111953x1_2 : Sum (page 111953) 32 32 (-6629) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111953x2_3 : Sum (page 111953) 64 7 3043 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111953x1_3 : Sum (page 111953) 32 39 (-3586) := join (a:=32) (n:=32) (m:=7) (z:=(-6629)) (w:=3043) p111953x1_2 p111953x2_3
private theorem p111953x0_3 : Sum (page 111953) 0 71 4602 := join (a:=0) (n:=32) (m:=39) (z:=8188) (w:=(-3586)) p111953x0_1 p111953x1_3
private theorem r111953 : Mixed 111953 111954 := rect_one (certify (K:=122) (blocks:=71) (s:=(-209)) (t:=4602) (by decide +kernel) s111953x0_1 p111953x0_3 (by decide +kernel))
private theorem g111953 : Mixed 111954 111959 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s111959x0_1 : Sum (candidate 111959) 1 122 (-230) := checked (by decide +kernel)
private theorem p111959x0_1 : Sum (page 111959) 0 32 8198 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111959x1_2 : Sum (page 111959) 32 32 (-6615) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111959x2_3 : Sum (page 111959) 64 7 3040 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111959x1_3 : Sum (page 111959) 32 39 (-3575) := join (a:=32) (n:=32) (m:=7) (z:=(-6615)) (w:=3040) p111959x1_2 p111959x2_3
private theorem p111959x0_3 : Sum (page 111959) 0 71 4623 := join (a:=0) (n:=32) (m:=39) (z:=8198) (w:=(-3575)) p111959x0_1 p111959x1_3
private theorem r111959 : Mixed 111959 111960 := rect_one (certify (K:=122) (blocks:=71) (s:=(-230)) (t:=4623) (by decide +kernel) s111959x0_1 p111959x0_3 (by decide +kernel))
private theorem g111959 : Mixed 111960 111973 := from_sparse (skip_interval (n:=13) (w:=0x4148083620098080a0401808ce08) (by decide +kernel))
private theorem s111973x0_1 : Sum (candidate 111973) 1 122 (-249) := checked (by decide +kernel)
private theorem p111973x0_1 : Sum (page 111973) 0 32 8214 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111973x1_2 : Sum (page 111973) 32 32 (-6611) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111973x2_3 : Sum (page 111973) 64 7 3039 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111973x1_3 : Sum (page 111973) 32 39 (-3572) := join (a:=32) (n:=32) (m:=7) (z:=(-6611)) (w:=3039) p111973x1_2 p111973x2_3
private theorem p111973x0_3 : Sum (page 111973) 0 71 4642 := join (a:=0) (n:=32) (m:=39) (z:=8214) (w:=(-3572)) p111973x0_1 p111973x1_3
private theorem r111973 : Mixed 111973 111974 := rect_one (certify (K:=122) (blocks:=71) (s:=(-249)) (t:=4642) (by decide +kernel) s111973x0_1 p111973x0_3 (by decide +kernel))
private theorem g111973 : Mixed 111974 111977 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s111977x0_1 : Sum (candidate 111977) 1 122 (-260) := checked (by decide +kernel)
private theorem p111977x0_1 : Sum (page 111977) 0 32 8220 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111977x1_2 : Sum (page 111977) 32 32 (-6603) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111977x2_3 : Sum (page 111977) 64 7 3036 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111977x1_3 : Sum (page 111977) 32 39 (-3567) := join (a:=32) (n:=32) (m:=7) (z:=(-6603)) (w:=3036) p111977x1_2 p111977x2_3
private theorem p111977x0_3 : Sum (page 111977) 0 71 4653 := join (a:=0) (n:=32) (m:=39) (z:=8220) (w:=(-3567)) p111977x0_1 p111977x1_3
private theorem r111977 : Mixed 111977 111978 := rect_one (certify (K:=122) (blocks:=71) (s:=(-260)) (t:=4653) (by decide +kernel) s111977x0_1 p111977x0_3 (by decide +kernel))
private theorem g111977 : Mixed 111978 111997 := from_sparse (skip_interval (n:=19) (w:=0x100a020182016021a810120202840e202018100e02) (by decide +kernel))
private theorem s111997x0_1 : Sum (candidate 111997) 1 122 (-269) := checked (by decide +kernel)
private theorem p111997x0_1 : Sum (page 111997) 0 32 8283 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111997x1_2 : Sum (page 111997) 32 32 (-6647) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111997x2_3 : Sum (page 111997) 64 7 3026 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111997x1_3 : Sum (page 111997) 32 39 (-3621) := join (a:=32) (n:=32) (m:=7) (z:=(-6647)) (w:=3026) p111997x1_2 p111997x2_3
private theorem p111997x0_3 : Sum (page 111997) 0 71 4662 := join (a:=0) (n:=32) (m:=39) (z:=8283) (w:=(-3621)) p111997x0_1 p111997x1_3
private theorem r111997 : Mixed 111997 111998 := rect_one (certify (K:=122) (blocks:=71) (s:=(-269)) (t:=4662) (by decide +kernel) s111997x0_1 p111997x0_3 (by decide +kernel))
private theorem g111997 : Mixed 111998 112019 := from_sparse (skip_interval (n:=21) (w:=0x2018400a02058100602328200e02048103e0217a000602) (by decide +kernel))
private theorem s112019x0_1 : Sum (candidate 112019) 1 122 (-237) := checked (by decide +kernel)
private theorem p112019x0_1 : Sum (page 112019) 0 32 8247 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112019x1_2 : Sum (page 112019) 32 32 (-6645) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112019x2_3 : Sum (page 112019) 64 7 3028 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112019x1_3 : Sum (page 112019) 32 39 (-3617) := join (a:=32) (n:=32) (m:=7) (z:=(-6645)) (w:=3028) p112019x1_2 p112019x2_3
private theorem p112019x0_3 : Sum (page 112019) 0 71 4630 := join (a:=0) (n:=32) (m:=39) (z:=8247) (w:=(-3617)) p112019x0_1 p112019x1_3
private theorem r112019 : Mixed 112019 112020 := rect_one (certify (K:=122) (blocks:=71) (s:=(-237)) (t:=4630) (by decide +kernel) s112019x0_1 p112019x0_3 (by decide +kernel))
private theorem g112019 : Mixed 112020 112031 := from_sparse (skip_interval (n:=11) (w:=0x806040e8083208798080e04) (by decide +kernel))
private theorem s112031x0_1 : Sum (candidate 112031) 1 122 (-280) := checked (by decide +kernel)
private theorem p112031x0_1 : Sum (page 112031) 0 32 8235 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112031x1_2 : Sum (page 112031) 32 32 (-6601) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112031x2_3 : Sum (page 112031) 64 7 3039 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112031x1_3 : Sum (page 112031) 32 39 (-3562) := join (a:=32) (n:=32) (m:=7) (z:=(-6601)) (w:=3039) p112031x1_2 p112031x2_3
private theorem p112031x0_3 : Sum (page 112031) 0 71 4673 := join (a:=0) (n:=32) (m:=39) (z:=8235) (w:=(-3562)) p112031x0_1 p112031x1_3
private theorem r112031 : Mixed 112031 112032 := rect_one (certify (K:=122) (blocks:=71) (s:=(-280)) (t:=4673) (by decide +kernel) s112031x0_1 p112031x0_3 (by decide +kernel))
private theorem g112031 : Mixed 112032 112061 := from_sparse (skip_interval (n:=29) (w:=0x40480816080280806042c8080e10018080a040980812085a8098e04018082e20) (by decide +kernel))
private theorem s112061x0_1 : Sum (candidate 112061) 1 122 (-210) := checked (by decide +kernel)
private theorem p112061x0_1 : Sum (page 112061) 0 32 8220 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112061x1_2 : Sum (page 112061) 32 32 (-6637) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112061x2_3 : Sum (page 112061) 64 7 3020 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112061x1_3 : Sum (page 112061) 32 39 (-3617) := join (a:=32) (n:=32) (m:=7) (z:=(-6637)) (w:=3020) p112061x1_2 p112061x2_3
private theorem p112061x0_3 : Sum (page 112061) 0 71 4603 := join (a:=0) (n:=32) (m:=39) (z:=8220) (w:=(-3617)) p112061x0_1 p112061x1_3
private theorem r112061 : Mixed 112061 112062 := rect_one (certify (K:=122) (blocks:=71) (s:=(-210)) (t:=4603) (by decide +kernel) s112061x0_1 p112061x0_3 (by decide +kernel))
private theorem g112061 : Mixed 112062 112067 := from_sparse (skip_interval (n:=5) (w:=0x2019006202) (by decide +kernel))
private theorem s112067x0_1 : Sum (candidate 112067) 1 122 (-251) := checked (by decide +kernel)
private theorem p112067x0_1 : Sum (page 112067) 0 32 8205 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112067x1_2 : Sum (page 112067) 32 32 (-6593) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112067x2_3 : Sum (page 112067) 64 7 3032 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112067x1_3 : Sum (page 112067) 32 39 (-3561) := join (a:=32) (n:=32) (m:=7) (z:=(-6593)) (w:=3032) p112067x1_2 p112067x2_3
private theorem p112067x0_3 : Sum (page 112067) 0 71 4644 := join (a:=0) (n:=32) (m:=39) (z:=8205) (w:=(-3561)) p112067x0_1 p112067x1_3
private theorem r112067 : Mixed 112067 112068 := rect_one (certify (K:=122) (blocks:=71) (s:=(-251)) (t:=4644) (by decide +kernel) s112067x0_1 p112067x0_3 (by decide +kernel))
private theorem g112067 : Mixed 112068 112069 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s112069x0_1 : Sum (candidate 112069) 1 122 (-259) := checked (by decide +kernel)
private theorem p112069x0_1 : Sum (page 112069) 0 32 8218 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112069x1_2 : Sum (page 112069) 32 32 (-6595) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112069x2_3 : Sum (page 112069) 64 7 3029 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112069x1_3 : Sum (page 112069) 32 39 (-3566) := join (a:=32) (n:=32) (m:=7) (z:=(-6595)) (w:=3029) p112069x1_2 p112069x2_3
private theorem p112069x0_3 : Sum (page 112069) 0 71 4652 := join (a:=0) (n:=32) (m:=39) (z:=8218) (w:=(-3566)) p112069x0_1 p112069x1_3
private theorem r112069 : Mixed 112069 112070 := rect_one (certify (K:=122) (blocks:=71) (s:=(-259)) (t:=4652) (by decide +kernel) s112069x0_1 p112069x0_3 (by decide +kernel))
private theorem g112069 : Mixed 112070 112087 := from_sparse (skip_interval (n:=17) (w:=0x20281006020884016020d8103202068200602) (by decide +kernel))
private theorem s112087x0_1 : Sum (candidate 112087) 1 124 (-177) := checked (by decide +kernel)
private theorem p112087x0_1 : Sum (page 112087) 0 32 8191 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112087x1_2 : Sum (page 112087) 32 32 (-6589) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112087x2_3 : Sum (page 112087) 64 6 1924 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112087x1_3 : Sum (page 112087) 32 38 (-4665) := join (a:=32) (n:=32) (m:=6) (z:=(-6589)) (w:=1924) p112087x1_2 p112087x2_3
private theorem p112087x0_3 : Sum (page 112087) 0 70 3526 := join (a:=0) (n:=32) (m:=38) (z:=8191) (w:=(-4665)) p112087x0_1 p112087x1_3
private theorem r112087 : Mixed 112087 112088 := rect_one (certify (K:=124) (blocks:=70) (s:=(-177)) (t:=3526) (by decide +kernel) s112087x0_1 p112087x0_3 (by decide +kernel))
private theorem g112087 : Mixed 112088 112097 := from_sparse (skip_interval (n:=9) (w:=0x20048098a04038080608) (by decide +kernel))
private theorem s112097x0_1 : Sum (candidate 112097) 1 124 (-176) := checked (by decide +kernel)
private theorem p112097x0_1 : Sum (page 112097) 0 32 8199 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112097x1_2 : Sum (page 112097) 32 32 (-6597) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112097x2_3 : Sum (page 112097) 64 6 1923 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112097x1_3 : Sum (page 112097) 32 38 (-4674) := join (a:=32) (n:=32) (m:=6) (z:=(-6597)) (w:=1923) p112097x1_2 p112097x2_3
private theorem p112097x0_3 : Sum (page 112097) 0 70 3525 := join (a:=0) (n:=32) (m:=38) (z:=8199) (w:=(-4674)) p112097x0_1 p112097x1_3
private theorem r112097 : Mixed 112097 112098 := rect_one (certify (K:=124) (blocks:=70) (s:=(-176)) (t:=3525) (by decide +kernel) s112097x0_1 p112097x0_3 (by decide +kernel))
private theorem g112097 : Mixed 112098 112103 := from_sparse (skip_interval (n:=5) (w:=0x2018101a02) (by decide +kernel))
private theorem s112103x0_1 : Sum (candidate 112103) 1 124 (-183) := checked (by decide +kernel)
private theorem p112103x0_1 : Sum (page 112103) 0 32 8218 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112103x1_2 : Sum (page 112103) 32 32 (-6610) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112103x2_3 : Sum (page 112103) 64 6 1924 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112103x1_3 : Sum (page 112103) 32 38 (-4686) := join (a:=32) (n:=32) (m:=6) (z:=(-6610)) (w:=1924) p112103x1_2 p112103x2_3
private theorem p112103x0_3 : Sum (page 112103) 0 70 3532 := join (a:=0) (n:=32) (m:=38) (z:=8218) (w:=(-4686)) p112103x0_1 p112103x1_3
private theorem r112103 : Mixed 112103 112104 := rect_one (certify (K:=124) (blocks:=70) (s:=(-183)) (t:=3532) (by decide +kernel) s112103x0_1 p112103x0_3 (by decide +kernel))
private theorem g112103 : Mixed 112104 112111 := from_sparse (skip_interval (n:=7) (w:=0x88e04018080a08) (by decide +kernel))
private theorem s112111x0_1 : Sum (candidate 112111) 1 124 (-184) := checked (by decide +kernel)
private theorem p112111x0_1 : Sum (page 112111) 0 32 8219 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112111x1_2 : Sum (page 112111) 32 32 (-6601) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112111x2_3 : Sum (page 112111) 64 6 1915 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112111x1_3 : Sum (page 112111) 32 38 (-4686) := join (a:=32) (n:=32) (m:=6) (z:=(-6601)) (w:=1915) p112111x1_2 p112111x2_3
private theorem p112111x0_3 : Sum (page 112111) 0 70 3533 := join (a:=0) (n:=32) (m:=38) (z:=8219) (w:=(-4686)) p112111x0_1 p112111x1_3
private theorem r112111 : Mixed 112111 112112 := rect_one (certify (K:=124) (blocks:=70) (s:=(-184)) (t:=3533) (by decide +kernel) s112111x0_1 p112111x0_3 (by decide +kernel))
private theorem g112111 : Mixed 112112 112121 := from_sparse (skip_interval (n:=9) (w:=0x8018097e04028081210) (by decide +kernel))
private theorem s112121x0_1 : Sum (candidate 112121) 1 124 (-182) := checked (by decide +kernel)
private theorem p112121x0_1 : Sum (page 112121) 0 32 8177 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112121x1_2 : Sum (page 112121) 32 32 (-6567) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112121x2_3 : Sum (page 112121) 64 6 1921 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112121x1_3 : Sum (page 112121) 32 38 (-4646) := join (a:=32) (n:=32) (m:=6) (z:=(-6567)) (w:=1921) p112121x1_2 p112121x2_3
private theorem p112121x0_3 : Sum (page 112121) 0 70 3531 := join (a:=0) (n:=32) (m:=38) (z:=8177) (w:=(-4646)) p112121x0_1 p112121x1_3
private theorem r112121 : Mixed 112121 112122 := rect_one (certify (K:=124) (blocks:=70) (s:=(-182)) (t:=3531) (by decide +kernel) s112121x0_1 p112121x0_3 (by decide +kernel))
private theorem g112121 : Mixed 112122 112129 := from_sparse (skip_interval (n:=7) (w:=0x36c3e02018101602) (by decide +kernel))
private theorem s112129x0_1 : Sum (candidate 112129) 1 124 (-171) := checked (by decide +kernel)
private theorem p112129x0_1 : Sum (page 112129) 0 32 8170 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112129x1_2 : Sum (page 112129) 32 32 (-6564) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112129x2_3 : Sum (page 112129) 64 6 1914 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112129x1_3 : Sum (page 112129) 32 38 (-4650) := join (a:=32) (n:=32) (m:=6) (z:=(-6564)) (w:=1914) p112129x1_2 p112129x2_3
private theorem p112129x0_3 : Sum (page 112129) 0 70 3520 := join (a:=0) (n:=32) (m:=38) (z:=8170) (w:=(-4650)) p112129x0_1 p112129x1_3
private theorem r112129 : Mixed 112129 112130 := rect_one (certify (K:=124) (blocks:=70) (s:=(-171)) (t:=3520) (by decide +kernel) s112129x0_1 p112129x0_3 (by decide +kernel))
private theorem g112129 : Mixed 112130 112139 := from_sparse (skip_interval (n:=9) (w:=0x2018200a02038103602) (by decide +kernel))
private theorem s112139x0_1 : Sum (candidate 112139) 1 124 (-177) := checked (by decide +kernel)
private theorem p112139x0_1 : Sum (page 112139) 0 32 8169 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112139x1_2 : Sum (page 112139) 32 32 (-6559) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112139x2_3 : Sum (page 112139) 64 6 1916 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112139x1_3 : Sum (page 112139) 32 38 (-4643) := join (a:=32) (n:=32) (m:=6) (z:=(-6559)) (w:=1916) p112139x1_2 p112139x2_3
private theorem p112139x0_3 : Sum (page 112139) 0 70 3526 := join (a:=0) (n:=32) (m:=38) (z:=8169) (w:=(-4643)) p112139x0_1 p112139x1_3
private theorem r112139 : Mixed 112139 112140 := rect_one (certify (K:=124) (blocks:=70) (s:=(-177)) (t:=3526) (by decide +kernel) s112139x0_1 p112139x0_3 (by decide +kernel))
private theorem g112139 : Mixed 112140 112153 := from_sparse (skip_interval (n:=13) (w:=0x8068081204038080a1001808fe04) (by decide +kernel))
private theorem s112153x0_1 : Sum (candidate 112153) 1 124 (-209) := checked (by decide +kernel)
private theorem p112153x0_1 : Sum (page 112153) 0 32 8205 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112153x1_2 : Sum (page 112153) 32 32 (-6559) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112153x2_3 : Sum (page 112153) 64 6 1912 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112153x1_3 : Sum (page 112153) 32 38 (-4647) := join (a:=32) (n:=32) (m:=6) (z:=(-6559)) (w:=1912) p112153x1_2 p112153x2_3
private theorem p112153x0_3 : Sum (page 112153) 0 70 3558 := join (a:=0) (n:=32) (m:=38) (z:=8205) (w:=(-4647)) p112153x0_1 p112153x1_3
private theorem r112153 : Mixed 112153 112154 := rect_one (certify (K:=124) (blocks:=70) (s:=(-209)) (t:=3558) (by decide +kernel) s112153x0_1 p112153x0_3 (by decide +kernel))
private theorem g112153 : Mixed 112154 112163 := from_sparse (skip_interval (n:=9) (w:=0x2018807602098100602) (by decide +kernel))
private theorem s112163x0_1 : Sum (candidate 112163) 1 124 (-201) := checked (by decide +kernel)
private theorem p112163x0_1 : Sum (page 112163) 0 32 8211 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112163x1_2 : Sum (page 112163) 32 32 (-6577) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112163x2_3 : Sum (page 112163) 64 6 1916 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112163x1_3 : Sum (page 112163) 32 38 (-4661) := join (a:=32) (n:=32) (m:=6) (z:=(-6577)) (w:=1916) p112163x1_2 p112163x2_3
private theorem p112163x0_3 : Sum (page 112163) 0 70 3550 := join (a:=0) (n:=32) (m:=38) (z:=8211) (w:=(-4661)) p112163x0_1 p112163x1_3
private theorem r112163 : Mixed 112163 112164 := rect_one (certify (K:=124) (blocks:=70) (s:=(-201)) (t:=3550) (by decide +kernel) s112163x0_1 p112163x0_3 (by decide +kernel))
private theorem g112163 : Mixed 112164 112181 := from_sparse (skip_interval (n:=17) (w:=0x4018081a100c80806040b809be08048080a04) (by decide +kernel))
private theorem s112181x0_1 : Sum (candidate 112181) 1 124 (-203) := checked (by decide +kernel)
private theorem p112181x0_1 : Sum (page 112181) 0 32 8211 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112181x1_2 : Sum (page 112181) 32 32 (-6589) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112181x2_3 : Sum (page 112181) 64 6 1930 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112181x1_3 : Sum (page 112181) 32 38 (-4659) := join (a:=32) (n:=32) (m:=6) (z:=(-6589)) (w:=1930) p112181x1_2 p112181x2_3
private theorem p112181x0_3 : Sum (page 112181) 0 70 3552 := join (a:=0) (n:=32) (m:=38) (z:=8211) (w:=(-4659)) p112181x0_1 p112181x1_3
private theorem r112181 : Mixed 112181 112182 := rect_one (certify (K:=124) (blocks:=70) (s:=(-203)) (t:=3552) (by decide +kernel) s112181x0_1 p112181x0_3 (by decide +kernel))
private theorem g112181 : Mixed 112182 112199 := from_sparse (skip_interval (n:=17) (w:=0x2018100a024b9000602038105602288202202) (by decide +kernel))
private theorem s112199x0_1 : Sum (candidate 112199) 1 124 (-202) := checked (by decide +kernel)
private theorem p112199x0_1 : Sum (page 112199) 0 32 8244 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112199x1_2 : Sum (page 112199) 32 32 (-6637) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112199x2_3 : Sum (page 112199) 64 6 1944 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112199x1_3 : Sum (page 112199) 32 38 (-4693) := join (a:=32) (n:=32) (m:=6) (z:=(-6637)) (w:=1944) p112199x1_2 p112199x2_3
private theorem p112199x0_3 : Sum (page 112199) 0 70 3551 := join (a:=0) (n:=32) (m:=38) (z:=8244) (w:=(-4693)) p112199x0_1 p112199x1_3
private theorem r112199 : Mixed 112199 112200 := rect_one (certify (K:=124) (blocks:=70) (s:=(-202)) (t:=3551) (by decide +kernel) s112199x0_1 p112199x0_3 (by decide +kernel))
private theorem g112199 : Mixed 112200 112207 := from_sparse (skip_interval (n:=7) (w:=0x80a04048083a08) (by decide +kernel))
private theorem s112207x0_1 : Sum (candidate 112207) 1 124 (-166) := checked (by decide +kernel)
private theorem p112207x0_1 : Sum (page 112207) 0 32 8208 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112207x1_2 : Sum (page 112207) 32 32 (-6629) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112207x2_3 : Sum (page 112207) 64 6 1936 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112207x1_3 : Sum (page 112207) 32 38 (-4693) := join (a:=32) (n:=32) (m:=6) (z:=(-6629)) (w:=1936) p112207x1_2 p112207x2_3
private theorem p112207x0_3 : Sum (page 112207) 0 70 3515 := join (a:=0) (n:=32) (m:=38) (z:=8208) (w:=(-4693)) p112207x0_1 p112207x1_3
private theorem r112207 : Mixed 112207 112208 := rect_one (certify (K:=124) (blocks:=70) (s:=(-166)) (t:=3515) (by decide +kernel) s112207x0_1 p112207x0_3 (by decide +kernel))
private theorem g112207 : Mixed 112208 112213 := from_sparse (skip_interval (n:=5) (w:=0x4058080610) (by decide +kernel))
private theorem s112213x0_1 : Sum (candidate 112213) 1 124 (-159) := checked (by decide +kernel)
private theorem p112213x0_1 : Sum (page 112213) 0 32 8197 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112213x1_2 : Sum (page 112213) 32 32 (-6628) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112213x2_3 : Sum (page 112213) 64 6 1939 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112213x1_3 : Sum (page 112213) 32 38 (-4689) := join (a:=32) (n:=32) (m:=6) (z:=(-6628)) (w:=1939) p112213x1_2 p112213x2_3
private theorem p112213x0_3 : Sum (page 112213) 0 70 3508 := join (a:=0) (n:=32) (m:=38) (z:=8197) (w:=(-4689)) p112213x0_1 p112213x1_3
private theorem r112213 : Mixed 112213 112214 := rect_one (certify (K:=124) (blocks:=70) (s:=(-159)) (t:=3508) (by decide +kernel) s112213x0_1 p112213x0_3 (by decide +kernel))
private theorem g112213 : Mixed 112214 112223 := from_sparse (skip_interval (n:=9) (w:=0x2048124a02038200602) (by decide +kernel))
private theorem s112223x0_1 : Sum (candidate 112223) 1 124 (-119) := checked (by decide +kernel)
private theorem p112223x0_1 : Sum (page 112223) 0 32 8201 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112223x1_2 : Sum (page 112223) 32 32 (-6660) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112223x2_3 : Sum (page 112223) 64 6 1927 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112223x1_3 : Sum (page 112223) 32 38 (-4733) := join (a:=32) (n:=32) (m:=6) (z:=(-6660)) (w:=1927) p112223x1_2 p112223x2_3
private theorem p112223x0_3 : Sum (page 112223) 0 70 3468 := join (a:=0) (n:=32) (m:=38) (z:=8201) (w:=(-4733)) p112223x0_1 p112223x1_3
private theorem r112223 : Mixed 112223 112224 := rect_one (certify (K:=124) (blocks:=70) (s:=(-119)) (t:=3468) (by decide +kernel) s112223x0_1 p112223x0_3 (by decide +kernel))
private theorem g112223 : Mixed 112224 112237 := from_sparse (skip_interval (n:=13) (w:=0x4028080608038081a04018083220) (by decide +kernel))
private theorem s112237x0_1 : Sum (candidate 112237) 1 124 (-80) := checked (by decide +kernel)
private theorem p112237x0_1 : Sum (page 112237) 0 32 8201 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112237x1_2 : Sum (page 112237) 32 32 (-6702) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112237x2_3 : Sum (page 112237) 64 6 1930 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112237x1_3 : Sum (page 112237) 32 38 (-4772) := join (a:=32) (n:=32) (m:=6) (z:=(-6702)) (w:=1930) p112237x1_2 p112237x2_3
private theorem p112237x0_3 : Sum (page 112237) 0 70 3429 := join (a:=0) (n:=32) (m:=38) (z:=8201) (w:=(-4772)) p112237x0_1 p112237x1_3
private theorem r112237 : Mixed 112237 112238 := rect_one (certify (K:=124) (blocks:=70) (s:=(-80)) (t:=3429) (by decide +kernel) s112237x0_1 p112237x0_3 (by decide +kernel))
private theorem g112237 : Mixed 112238 112241 := from_sparse (skip_interval (n:=3) (w:=0x403602) (by decide +kernel))
private theorem s112241x0_1 : Sum (candidate 112241) 1 124 (-87) := checked (by decide +kernel)
private theorem p112241x0_1 : Sum (page 112241) 0 32 8198 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112241x1_2 : Sum (page 112241) 32 32 (-6688) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112241x2_3 : Sum (page 112241) 64 6 1926 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112241x1_3 : Sum (page 112241) 32 38 (-4762) := join (a:=32) (n:=32) (m:=6) (z:=(-6688)) (w:=1926) p112241x1_2 p112241x2_3
private theorem p112241x0_3 : Sum (page 112241) 0 70 3436 := join (a:=0) (n:=32) (m:=38) (z:=8198) (w:=(-4762)) p112241x0_1 p112241x1_3
private theorem r112241 : Mixed 112241 112242 := rect_one (certify (K:=124) (blocks:=70) (s:=(-87)) (t:=3436) (by decide +kernel) s112241x0_1 p112241x0_3 (by decide +kernel))
private theorem g112241 : Mixed 112242 112247 := from_sparse (skip_interval (n:=5) (w:=0x201810d602) (by decide +kernel))
private theorem h0_1 : Mixed 111731 111732 := r111731
private theorem h1_2 : Mixed 111732 111733 := g111731
private theorem h2_3 : Mixed 111733 111734 := r111733
private theorem h1_3 : Mixed 111732 111734 := mixed_join (b:=111733) h1_2 h2_3
private theorem h0_3 : Mixed 111731 111734 := mixed_join (b:=111732) h0_1 h1_3
private theorem h3_4 : Mixed 111734 111751 := g111733
private theorem h4_5 : Mixed 111751 111752 := r111751
private theorem h5_6 : Mixed 111752 111767 := g111751
private theorem h4_6 : Mixed 111751 111767 := mixed_join (b:=111752) h4_5 h5_6
private theorem h3_6 : Mixed 111734 111767 := mixed_join (b:=111751) h3_4 h4_6
private theorem h0_6 : Mixed 111731 111767 := mixed_join (b:=111734) h0_3 h3_6
private theorem h6_7 : Mixed 111767 111768 := r111767
private theorem h7_8 : Mixed 111768 111773 := g111767
private theorem h8_9 : Mixed 111773 111774 := r111773
private theorem h7_9 : Mixed 111768 111774 := mixed_join (b:=111773) h7_8 h8_9
private theorem h6_9 : Mixed 111767 111774 := mixed_join (b:=111768) h6_7 h7_9
private theorem h9_10 : Mixed 111774 111779 := g111773
private theorem h10_11 : Mixed 111779 111780 := r111779
private theorem h11_12 : Mixed 111780 111781 := g111779
private theorem h10_12 : Mixed 111779 111781 := mixed_join (b:=111780) h10_11 h11_12
private theorem h9_12 : Mixed 111774 111781 := mixed_join (b:=111779) h9_10 h10_12
private theorem h6_12 : Mixed 111767 111781 := mixed_join (b:=111774) h6_9 h9_12
private theorem h0_12 : Mixed 111731 111781 := mixed_join (b:=111767) h0_6 h6_12
private theorem h12_13 : Mixed 111781 111782 := r111781
private theorem h13_14 : Mixed 111782 111791 := g111781
private theorem h14_15 : Mixed 111791 111792 := r111791
private theorem h13_15 : Mixed 111782 111792 := mixed_join (b:=111791) h13_14 h14_15
private theorem h12_15 : Mixed 111781 111792 := mixed_join (b:=111782) h12_13 h13_15
private theorem h15_16 : Mixed 111792 111799 := g111791
private theorem h16_17 : Mixed 111799 111800 := r111799
private theorem h17_18 : Mixed 111800 111821 := g111799
private theorem h16_18 : Mixed 111799 111821 := mixed_join (b:=111800) h16_17 h17_18
private theorem h15_18 : Mixed 111792 111821 := mixed_join (b:=111799) h15_16 h16_18
private theorem h12_18 : Mixed 111781 111821 := mixed_join (b:=111792) h12_15 h15_18
private theorem h18_19 : Mixed 111821 111822 := r111821
private theorem h19_20 : Mixed 111822 111827 := g111821
private theorem h20_21 : Mixed 111827 111828 := r111827
private theorem h19_21 : Mixed 111822 111828 := mixed_join (b:=111827) h19_20 h20_21
private theorem h18_21 : Mixed 111821 111828 := mixed_join (b:=111822) h18_19 h19_21
private theorem h21_22 : Mixed 111828 111829 := g111827
private theorem h22_23 : Mixed 111829 111830 := r111829
private theorem h23_24 : Mixed 111830 111833 := g111829
private theorem h22_24 : Mixed 111829 111833 := mixed_join (b:=111830) h22_23 h23_24
private theorem h21_24 : Mixed 111828 111833 := mixed_join (b:=111829) h21_22 h22_24
private theorem h18_24 : Mixed 111821 111833 := mixed_join (b:=111828) h18_21 h21_24
private theorem h12_24 : Mixed 111781 111833 := mixed_join (b:=111821) h12_18 h18_24
private theorem h0_24 : Mixed 111731 111833 := mixed_join (b:=111781) h0_12 h12_24
private theorem h24_25 : Mixed 111833 111834 := r111833
private theorem h25_26 : Mixed 111834 111847 := g111833
private theorem h26_27 : Mixed 111847 111848 := r111847
private theorem h25_27 : Mixed 111834 111848 := mixed_join (b:=111847) h25_26 h26_27
private theorem h24_27 : Mixed 111833 111848 := mixed_join (b:=111834) h24_25 h25_27
private theorem h27_28 : Mixed 111848 111857 := g111847
private theorem h28_29 : Mixed 111857 111858 := r111857
private theorem h29_30 : Mixed 111858 111863 := g111857
private theorem h28_30 : Mixed 111857 111863 := mixed_join (b:=111858) h28_29 h29_30
private theorem h27_30 : Mixed 111848 111863 := mixed_join (b:=111857) h27_28 h28_30
private theorem h24_30 : Mixed 111833 111863 := mixed_join (b:=111848) h24_27 h27_30
private theorem h30_31 : Mixed 111863 111864 := r111863
private theorem h31_32 : Mixed 111864 111869 := g111863
private theorem h32_33 : Mixed 111869 111870 := r111869
private theorem h31_33 : Mixed 111864 111870 := mixed_join (b:=111869) h31_32 h32_33
private theorem h30_33 : Mixed 111863 111870 := mixed_join (b:=111864) h30_31 h31_33
private theorem h33_34 : Mixed 111870 111871 := g111869
private theorem h34_35 : Mixed 111871 111872 := r111871
private theorem h35_36 : Mixed 111872 111893 := g111871
private theorem h34_36 : Mixed 111871 111893 := mixed_join (b:=111872) h34_35 h35_36
private theorem h33_36 : Mixed 111870 111893 := mixed_join (b:=111871) h33_34 h34_36
private theorem h30_36 : Mixed 111863 111893 := mixed_join (b:=111870) h30_33 h33_36
private theorem h24_36 : Mixed 111833 111893 := mixed_join (b:=111863) h24_30 h30_36
private theorem h36_37 : Mixed 111893 111894 := r111893
private theorem h37_38 : Mixed 111894 111913 := g111893
private theorem h38_39 : Mixed 111913 111914 := r111913
private theorem h37_39 : Mixed 111894 111914 := mixed_join (b:=111913) h37_38 h38_39
private theorem h36_39 : Mixed 111893 111914 := mixed_join (b:=111894) h36_37 h37_39
private theorem h39_40 : Mixed 111914 111919 := g111913
private theorem h40_41 : Mixed 111919 111920 := r111919
private theorem h41_42 : Mixed 111920 111949 := g111919
private theorem h40_42 : Mixed 111919 111949 := mixed_join (b:=111920) h40_41 h41_42
private theorem h39_42 : Mixed 111914 111949 := mixed_join (b:=111919) h39_40 h40_42
private theorem h36_42 : Mixed 111893 111949 := mixed_join (b:=111914) h36_39 h39_42
private theorem h42_43 : Mixed 111949 111950 := r111949
private theorem h43_44 : Mixed 111950 111953 := g111949
private theorem h44_45 : Mixed 111953 111954 := r111953
private theorem h43_45 : Mixed 111950 111954 := mixed_join (b:=111953) h43_44 h44_45
private theorem h42_45 : Mixed 111949 111954 := mixed_join (b:=111950) h42_43 h43_45
private theorem h45_46 : Mixed 111954 111959 := g111953
private theorem h46_47 : Mixed 111959 111960 := r111959
private theorem h47_48 : Mixed 111960 111973 := g111959
private theorem h46_48 : Mixed 111959 111973 := mixed_join (b:=111960) h46_47 h47_48
private theorem h45_48 : Mixed 111954 111973 := mixed_join (b:=111959) h45_46 h46_48
private theorem h42_48 : Mixed 111949 111973 := mixed_join (b:=111954) h42_45 h45_48
private theorem h36_48 : Mixed 111893 111973 := mixed_join (b:=111949) h36_42 h42_48
private theorem h24_48 : Mixed 111833 111973 := mixed_join (b:=111893) h24_36 h36_48
private theorem h0_48 : Mixed 111731 111973 := mixed_join (b:=111833) h0_24 h24_48
private theorem h48_49 : Mixed 111973 111974 := r111973
private theorem h49_50 : Mixed 111974 111977 := g111973
private theorem h50_51 : Mixed 111977 111978 := r111977
private theorem h49_51 : Mixed 111974 111978 := mixed_join (b:=111977) h49_50 h50_51
private theorem h48_51 : Mixed 111973 111978 := mixed_join (b:=111974) h48_49 h49_51
private theorem h51_52 : Mixed 111978 111997 := g111977
private theorem h52_53 : Mixed 111997 111998 := r111997
private theorem h53_54 : Mixed 111998 112019 := g111997
private theorem h52_54 : Mixed 111997 112019 := mixed_join (b:=111998) h52_53 h53_54
private theorem h51_54 : Mixed 111978 112019 := mixed_join (b:=111997) h51_52 h52_54
private theorem h48_54 : Mixed 111973 112019 := mixed_join (b:=111978) h48_51 h51_54
private theorem h54_55 : Mixed 112019 112020 := r112019
private theorem h55_56 : Mixed 112020 112031 := g112019
private theorem h56_57 : Mixed 112031 112032 := r112031
private theorem h55_57 : Mixed 112020 112032 := mixed_join (b:=112031) h55_56 h56_57
private theorem h54_57 : Mixed 112019 112032 := mixed_join (b:=112020) h54_55 h55_57
private theorem h57_58 : Mixed 112032 112061 := g112031
private theorem h58_59 : Mixed 112061 112062 := r112061
private theorem h59_60 : Mixed 112062 112067 := g112061
private theorem h58_60 : Mixed 112061 112067 := mixed_join (b:=112062) h58_59 h59_60
private theorem h57_60 : Mixed 112032 112067 := mixed_join (b:=112061) h57_58 h58_60
private theorem h54_60 : Mixed 112019 112067 := mixed_join (b:=112032) h54_57 h57_60
private theorem h48_60 : Mixed 111973 112067 := mixed_join (b:=112019) h48_54 h54_60
private theorem h60_61 : Mixed 112067 112068 := r112067
private theorem h61_62 : Mixed 112068 112069 := g112067
private theorem h62_63 : Mixed 112069 112070 := r112069
private theorem h61_63 : Mixed 112068 112070 := mixed_join (b:=112069) h61_62 h62_63
private theorem h60_63 : Mixed 112067 112070 := mixed_join (b:=112068) h60_61 h61_63
private theorem h63_64 : Mixed 112070 112087 := g112069
private theorem h64_65 : Mixed 112087 112088 := r112087
private theorem h65_66 : Mixed 112088 112097 := g112087
private theorem h64_66 : Mixed 112087 112097 := mixed_join (b:=112088) h64_65 h65_66
private theorem h63_66 : Mixed 112070 112097 := mixed_join (b:=112087) h63_64 h64_66
private theorem h60_66 : Mixed 112067 112097 := mixed_join (b:=112070) h60_63 h63_66
private theorem h66_67 : Mixed 112097 112098 := r112097
private theorem h67_68 : Mixed 112098 112103 := g112097
private theorem h68_69 : Mixed 112103 112104 := r112103
private theorem h67_69 : Mixed 112098 112104 := mixed_join (b:=112103) h67_68 h68_69
private theorem h66_69 : Mixed 112097 112104 := mixed_join (b:=112098) h66_67 h67_69
private theorem h69_70 : Mixed 112104 112111 := g112103
private theorem h70_71 : Mixed 112111 112112 := r112111
private theorem h71_72 : Mixed 112112 112121 := g112111
private theorem h70_72 : Mixed 112111 112121 := mixed_join (b:=112112) h70_71 h71_72
private theorem h69_72 : Mixed 112104 112121 := mixed_join (b:=112111) h69_70 h70_72
private theorem h66_72 : Mixed 112097 112121 := mixed_join (b:=112104) h66_69 h69_72
private theorem h60_72 : Mixed 112067 112121 := mixed_join (b:=112097) h60_66 h66_72
private theorem h48_72 : Mixed 111973 112121 := mixed_join (b:=112067) h48_60 h60_72
private theorem h72_73 : Mixed 112121 112122 := r112121
private theorem h73_74 : Mixed 112122 112129 := g112121
private theorem h74_75 : Mixed 112129 112130 := r112129
private theorem h73_75 : Mixed 112122 112130 := mixed_join (b:=112129) h73_74 h74_75
private theorem h72_75 : Mixed 112121 112130 := mixed_join (b:=112122) h72_73 h73_75
private theorem h75_76 : Mixed 112130 112139 := g112129
private theorem h76_77 : Mixed 112139 112140 := r112139
private theorem h77_78 : Mixed 112140 112153 := g112139
private theorem h76_78 : Mixed 112139 112153 := mixed_join (b:=112140) h76_77 h77_78
private theorem h75_78 : Mixed 112130 112153 := mixed_join (b:=112139) h75_76 h76_78
private theorem h72_78 : Mixed 112121 112153 := mixed_join (b:=112130) h72_75 h75_78
private theorem h78_79 : Mixed 112153 112154 := r112153
private theorem h79_80 : Mixed 112154 112163 := g112153
private theorem h80_81 : Mixed 112163 112164 := r112163
private theorem h79_81 : Mixed 112154 112164 := mixed_join (b:=112163) h79_80 h80_81
private theorem h78_81 : Mixed 112153 112164 := mixed_join (b:=112154) h78_79 h79_81
private theorem h81_82 : Mixed 112164 112181 := g112163
private theorem h82_83 : Mixed 112181 112182 := r112181
private theorem h83_84 : Mixed 112182 112199 := g112181
private theorem h82_84 : Mixed 112181 112199 := mixed_join (b:=112182) h82_83 h83_84
private theorem h81_84 : Mixed 112164 112199 := mixed_join (b:=112181) h81_82 h82_84
private theorem h78_84 : Mixed 112153 112199 := mixed_join (b:=112164) h78_81 h81_84
private theorem h72_84 : Mixed 112121 112199 := mixed_join (b:=112153) h72_78 h78_84
private theorem h84_85 : Mixed 112199 112200 := r112199
private theorem h85_86 : Mixed 112200 112207 := g112199
private theorem h86_87 : Mixed 112207 112208 := r112207
private theorem h85_87 : Mixed 112200 112208 := mixed_join (b:=112207) h85_86 h86_87
private theorem h84_87 : Mixed 112199 112208 := mixed_join (b:=112200) h84_85 h85_87
private theorem h87_88 : Mixed 112208 112213 := g112207
private theorem h88_89 : Mixed 112213 112214 := r112213
private theorem h89_90 : Mixed 112214 112223 := g112213
private theorem h88_90 : Mixed 112213 112223 := mixed_join (b:=112214) h88_89 h89_90
private theorem h87_90 : Mixed 112208 112223 := mixed_join (b:=112213) h87_88 h88_90
private theorem h84_90 : Mixed 112199 112223 := mixed_join (b:=112208) h84_87 h87_90
private theorem h90_91 : Mixed 112223 112224 := r112223
private theorem h91_92 : Mixed 112224 112237 := g112223
private theorem h92_93 : Mixed 112237 112238 := r112237
private theorem h91_93 : Mixed 112224 112238 := mixed_join (b:=112237) h91_92 h92_93
private theorem h90_93 : Mixed 112223 112238 := mixed_join (b:=112224) h90_91 h91_93
private theorem h93_94 : Mixed 112238 112241 := g112237
private theorem h94_95 : Mixed 112241 112242 := r112241
private theorem h95_96 : Mixed 112242 112247 := g112241
private theorem h94_96 : Mixed 112241 112247 := mixed_join (b:=112242) h94_95 h95_96
private theorem h93_96 : Mixed 112238 112247 := mixed_join (b:=112241) h93_94 h94_96
private theorem h90_96 : Mixed 112223 112247 := mixed_join (b:=112238) h90_93 h93_96
private theorem h84_96 : Mixed 112199 112247 := mixed_join (b:=112223) h84_90 h90_96
private theorem h72_96 : Mixed 112121 112247 := mixed_join (b:=112199) h72_84 h84_96
private theorem h48_96 : Mixed 111973 112247 := mixed_join (b:=112121) h48_72 h72_96
private theorem h0_96 : Mixed 111731 112247 := mixed_join (b:=111973) h0_48 h48_96
public theorem rows : Mixed 111731 112247 := h0_96
end ButheNumeric.Rect.RectGroup223
