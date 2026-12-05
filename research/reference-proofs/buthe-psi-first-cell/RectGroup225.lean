module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup225
private theorem s112877x0_1 : Sum (candidate 112877) 1 123 (-75) := checked (by decide +kernel)
private theorem p112877x0_1 : Sum (page 112877) 0 32 8169 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112877x1_2 : Sum (page 112877) 32 32 (-6692) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112877x2_3 : Sum (page 112877) 64 6 1920 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112877x1_3 : Sum (page 112877) 32 38 (-4772) := join (a:=32) (n:=32) (m:=6) (z:=(-6692)) (w:=1920) p112877x1_2 p112877x2_3
private theorem p112877x0_3 : Sum (page 112877) 0 70 3397 := join (a:=0) (n:=32) (m:=38) (z:=8169) (w:=(-4772)) p112877x0_1 p112877x1_3
private theorem r112877 : Mixed 112877 112878 := rect_one (certify (K:=123) (blocks:=70) (s:=(-75)) (t:=3397) (by decide +kernel) s112877x0_1 p112877x0_3 (by decide +kernel))
private theorem g112877 : Mixed 112878 112901 := from_sparse (skip_interval (n:=23) (w:=0x10060208c000a02018109e02038203602028113a02018401a02) (by decide +kernel))
private theorem s112901x0_1 : Sum (candidate 112901) 1 123 (-123) := checked (by decide +kernel)
private theorem p112901x0_1 : Sum (page 112901) 0 32 8166 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112901x1_2 : Sum (page 112901) 32 32 (-6615) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112901x2_3 : Sum (page 112901) 64 6 1894 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112901x1_3 : Sum (page 112901) 32 38 (-4721) := join (a:=32) (n:=32) (m:=6) (z:=(-6615)) (w:=1894) p112901x1_2 p112901x2_3
private theorem p112901x0_3 : Sum (page 112901) 0 70 3445 := join (a:=0) (n:=32) (m:=38) (z:=8166) (w:=(-4721)) p112901x0_1 p112901x1_3
private theorem r112901 : Mixed 112901 112902 := rect_one (certify (K:=123) (blocks:=70) (s:=(-123)) (t:=3445) (by decide +kernel) s112901x0_1 p112901x0_3 (by decide +kernel))
private theorem g112901 : Mixed 112902 112909 := from_sparse (skip_interval (n:=7) (w:=0x102e02048200e02) (by decide +kernel))
private theorem s112909x0_1 : Sum (candidate 112909) 1 123 (-124) := checked (by decide +kernel)
private theorem p112909x0_1 : Sum (page 112909) 0 32 8159 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112909x1_2 : Sum (page 112909) 32 32 (-6615) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112909x2_3 : Sum (page 112909) 64 6 1902 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112909x1_3 : Sum (page 112909) 32 38 (-4713) := join (a:=32) (n:=32) (m:=6) (z:=(-6615)) (w:=1902) p112909x1_2 p112909x2_3
private theorem p112909x0_3 : Sum (page 112909) 0 70 3446 := join (a:=0) (n:=32) (m:=38) (z:=8159) (w:=(-4713)) p112909x0_1 p112909x1_3
private theorem r112909 : Mixed 112909 112910 := rect_one (certify (K:=123) (blocks:=70) (s:=(-124)) (t:=3446) (by decide +kernel) s112909x0_1 p112909x0_3 (by decide +kernel))
private theorem g112909 : Mixed 112910 112913 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s112913x0_1 : Sum (candidate 112913) 1 123 (-137) := checked (by decide +kernel)
private theorem p112913x0_1 : Sum (page 112913) 0 32 8190 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112913x1_2 : Sum (page 112913) 32 32 (-6635) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112913x2_3 : Sum (page 112913) 64 6 1904 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112913x1_3 : Sum (page 112913) 32 38 (-4731) := join (a:=32) (n:=32) (m:=6) (z:=(-6635)) (w:=1904) p112913x1_2 p112913x2_3
private theorem p112913x0_3 : Sum (page 112913) 0 70 3459 := join (a:=0) (n:=32) (m:=38) (z:=8190) (w:=(-4731)) p112913x0_1 p112913x1_3
private theorem r112913 : Mixed 112913 112914 := rect_one (certify (K:=123) (blocks:=70) (s:=(-137)) (t:=3459) (by decide +kernel) s112913x0_1 p112913x0_3 (by decide +kernel))
private theorem g112913 : Mixed 112914 112919 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s112919x0_1 : Sum (candidate 112919) 1 123 (-139) := checked (by decide +kernel)
private theorem p112919x0_1 : Sum (page 112919) 0 32 8210 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112919x1_2 : Sum (page 112919) 32 32 (-6648) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112919x2_3 : Sum (page 112919) 64 6 1899 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112919x1_3 : Sum (page 112919) 32 38 (-4749) := join (a:=32) (n:=32) (m:=6) (z:=(-6648)) (w:=1899) p112919x1_2 p112919x2_3
private theorem p112919x0_3 : Sum (page 112919) 0 70 3461 := join (a:=0) (n:=32) (m:=38) (z:=8210) (w:=(-4749)) p112919x0_1 p112919x1_3
private theorem r112919 : Mixed 112919 112920 := rect_one (certify (K:=123) (blocks:=70) (s:=(-139)) (t:=3461) (by decide +kernel) s112919x0_1 p112919x0_3 (by decide +kernel))
private theorem g112919 : Mixed 112920 112921 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s112921x0_1 : Sum (candidate 112921) 1 123 (-149) := checked (by decide +kernel)
private theorem p112921x0_1 : Sum (page 112921) 0 32 8224 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112921x1_2 : Sum (page 112921) 32 32 (-6650) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112921x2_3 : Sum (page 112921) 64 6 1897 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112921x1_3 : Sum (page 112921) 32 38 (-4753) := join (a:=32) (n:=32) (m:=6) (z:=(-6650)) (w:=1897) p112921x1_2 p112921x2_3
private theorem p112921x0_3 : Sum (page 112921) 0 70 3471 := join (a:=0) (n:=32) (m:=38) (z:=8224) (w:=(-4753)) p112921x0_1 p112921x1_3
private theorem r112921 : Mixed 112921 112922 := rect_one (certify (K:=123) (blocks:=70) (s:=(-149)) (t:=3471) (by decide +kernel) s112921x0_1 p112921x0_3 (by decide +kernel))
private theorem g112921 : Mixed 112922 112927 := from_sparse (skip_interval (n:=5) (w:=0x20c8101202) (by decide +kernel))
private theorem s112927x0_1 : Sum (candidate 112927) 1 123 (-152) := checked (by decide +kernel)
private theorem p112927x0_1 : Sum (page 112927) 0 32 8232 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112927x1_2 : Sum (page 112927) 32 32 (-6652) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112927x2_3 : Sum (page 112927) 64 6 1894 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112927x1_3 : Sum (page 112927) 32 38 (-4758) := join (a:=32) (n:=32) (m:=6) (z:=(-6652)) (w:=1894) p112927x1_2 p112927x2_3
private theorem p112927x0_3 : Sum (page 112927) 0 70 3474 := join (a:=0) (n:=32) (m:=38) (z:=8232) (w:=(-4758)) p112927x0_1 p112927x1_3
private theorem r112927 : Mixed 112927 112928 := rect_one (certify (K:=123) (blocks:=70) (s:=(-152)) (t:=3474) (by decide +kernel) s112927x0_1 p112927x0_3 (by decide +kernel))
private theorem g112927 : Mixed 112928 112939 := from_sparse (skip_interval (n:=11) (w:=0x81608018083e04038080620) (by decide +kernel))
private theorem s112939x0_1 : Sum (candidate 112939) 1 123 (-119) := checked (by decide +kernel)
private theorem p112939x0_1 : Sum (page 112939) 0 32 8184 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112939x1_2 : Sum (page 112939) 32 32 (-6629) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112939x2_3 : Sum (page 112939) 64 6 1886 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112939x1_3 : Sum (page 112939) 32 38 (-4743) := join (a:=32) (n:=32) (m:=6) (z:=(-6629)) (w:=1886) p112939x1_2 p112939x2_3
private theorem p112939x0_3 : Sum (page 112939) 0 70 3441 := join (a:=0) (n:=32) (m:=38) (z:=8184) (w:=(-4743)) p112939x0_1 p112939x1_3
private theorem r112939 : Mixed 112939 112940 := rect_one (certify (K:=123) (blocks:=70) (s:=(-119)) (t:=3441) (by decide +kernel) s112939x0_1 p112939x0_3 (by decide +kernel))
private theorem g112939 : Mixed 112940 112951 := from_sparse (skip_interval (n:=11) (w:=0x96604018080a101a8083604) (by decide +kernel))
private theorem s112951x0_1 : Sum (candidate 112951) 1 123 (-143) := checked (by decide +kernel)
private theorem p112951x0_1 : Sum (page 112951) 0 32 8180 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112951x1_2 : Sum (page 112951) 32 32 (-6619) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112951x2_3 : Sum (page 112951) 64 6 1904 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112951x1_3 : Sum (page 112951) 32 38 (-4715) := join (a:=32) (n:=32) (m:=6) (z:=(-6619)) (w:=1904) p112951x1_2 p112951x2_3
private theorem p112951x0_3 : Sum (page 112951) 0 70 3465 := join (a:=0) (n:=32) (m:=38) (z:=8180) (w:=(-4715)) p112951x0_1 p112951x1_3
private theorem r112951 : Mixed 112951 112952 := rect_one (certify (K:=123) (blocks:=70) (s:=(-143)) (t:=3465) (by decide +kernel) s112951x0_1 p112951x0_3 (by decide +kernel))
private theorem g112951 : Mixed 112952 112967 := from_sparse (skip_interval (n:=15) (w:=0x80604298084a40048081a04028080608) (by decide +kernel))
private theorem s112967x0_1 : Sum (candidate 112967) 1 123 (-128) := checked (by decide +kernel)
private theorem p112967x0_1 : Sum (page 112967) 0 32 8142 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112967x1_2 : Sum (page 112967) 32 32 (-6602) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112967x2_3 : Sum (page 112967) 64 6 1910 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112967x1_3 : Sum (page 112967) 32 38 (-4692) := join (a:=32) (n:=32) (m:=6) (z:=(-6602)) (w:=1910) p112967x1_2 p112967x2_3
private theorem p112967x0_3 : Sum (page 112967) 0 70 3450 := join (a:=0) (n:=32) (m:=38) (z:=8142) (w:=(-4692)) p112967x0_1 p112967x1_3
private theorem r112967 : Mixed 112967 112968 := rect_one (certify (K:=123) (blocks:=70) (s:=(-128)) (t:=3450) (by decide +kernel) s112967x0_1 p112967x0_3 (by decide +kernel))
private theorem g112967 : Mixed 112968 112979 := from_sparse (skip_interval (n:=11) (w:=0x812100c8080e04018095a08) (by decide +kernel))
private theorem s112979x0_1 : Sum (candidate 112979) 1 123 (-113) := checked (by decide +kernel)
private theorem p112979x0_1 : Sum (page 112979) 0 32 8099 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112979x1_2 : Sum (page 112979) 32 32 (-6568) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112979x2_3 : Sum (page 112979) 64 6 1904 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112979x1_3 : Sum (page 112979) 32 38 (-4664) := join (a:=32) (n:=32) (m:=6) (z:=(-6568)) (w:=1904) p112979x1_2 p112979x2_3
private theorem p112979x0_3 : Sum (page 112979) 0 70 3435 := join (a:=0) (n:=32) (m:=38) (z:=8099) (w:=(-4664)) p112979x0_1 p112979x1_3
private theorem r112979 : Mixed 112979 112980 := rect_one (certify (K:=123) (blocks:=70) (s:=(-113)) (t:=3435) (by decide +kernel) s112979x0_1 p112979x0_3 (by decide +kernel))
private theorem g112979 : Mixed 112980 112997 := from_sparse (skip_interval (n:=17) (w:=0x44d80a7220338080604038080a08018081604) (by decide +kernel))
private theorem s112997x0_1 : Sum (candidate 112997) 1 123 (-153) := checked (by decide +kernel)
private theorem p112997x0_1 : Sum (page 112997) 0 32 8103 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112997x1_2 : Sum (page 112997) 32 32 (-6527) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112997x2_3 : Sum (page 112997) 64 6 1899 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112997x1_3 : Sum (page 112997) 32 38 (-4628) := join (a:=32) (n:=32) (m:=6) (z:=(-6527)) (w:=1899) p112997x1_2 p112997x2_3
private theorem p112997x0_3 : Sum (page 112997) 0 70 3475 := join (a:=0) (n:=32) (m:=38) (z:=8103) (w:=(-4628)) p112997x0_1 p112997x1_3
private theorem r112997 : Mixed 112997 112998 := rect_one (certify (K:=123) (blocks:=70) (s:=(-153)) (t:=3475) (by decide +kernel) s112997x0_1 p112997x0_3 (by decide +kernel))
private theorem g112997 : Mixed 112998 113011 := from_sparse (skip_interval (n:=13) (w:=0x2068400602028101602018202e02) (by decide +kernel))
private theorem s113011x0_1 : Sum (candidate 113011) 1 123 (-178) := checked (by decide +kernel)
private theorem p113011x0_1 : Sum (page 113011) 0 32 8134 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113011x1_2 : Sum (page 113011) 32 32 (-6532) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113011x2_3 : Sum (page 113011) 64 6 1898 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113011x1_3 : Sum (page 113011) 32 38 (-4634) := join (a:=32) (n:=32) (m:=6) (z:=(-6532)) (w:=1898) p113011x1_2 p113011x2_3
private theorem p113011x0_3 : Sum (page 113011) 0 70 3500 := join (a:=0) (n:=32) (m:=38) (z:=8134) (w:=(-4634)) p113011x0_1 p113011x1_3
private theorem r113011 : Mixed 113011 113012 := rect_one (certify (K:=123) (blocks:=70) (s:=(-178)) (t:=3500) (by decide +kernel) s113011x0_1 p113011x0_3 (by decide +kernel))
private theorem g113011 : Mixed 113012 113017 := from_sparse (skip_interval (n:=5) (w:=0x8028081204) (by decide +kernel))
private theorem s113017x0_1 : Sum (candidate 113017) 1 123 (-190) := checked (by decide +kernel)
private theorem p113017x0_1 : Sum (page 113017) 0 32 8130 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113017x1_2 : Sum (page 113017) 32 32 (-6516) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113017x2_3 : Sum (page 113017) 64 6 1898 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113017x1_3 : Sum (page 113017) 32 38 (-4618) := join (a:=32) (n:=32) (m:=6) (z:=(-6516)) (w:=1898) p113017x1_2 p113017x2_3
private theorem p113017x0_3 : Sum (page 113017) 0 70 3512 := join (a:=0) (n:=32) (m:=38) (z:=8130) (w:=(-4618)) p113017x0_1 p113017x1_3
private theorem r113017 : Mixed 113017 113018 := rect_one (certify (K:=123) (blocks:=70) (s:=(-190)) (t:=3512) (by decide +kernel) s113017x0_1 p113017x0_3 (by decide +kernel))
private theorem g113017 : Mixed 113018 113021 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s113021x0_1 : Sum (candidate 113021) 1 123 (-176) := checked (by decide +kernel)
private theorem p113021x0_1 : Sum (page 113021) 0 32 8120 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113021x1_2 : Sum (page 113021) 32 32 (-6516) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113021x2_3 : Sum (page 113021) 64 6 1894 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113021x1_3 : Sum (page 113021) 32 38 (-4622) := join (a:=32) (n:=32) (m:=6) (z:=(-6516)) (w:=1894) p113021x1_2 p113021x2_3
private theorem p113021x0_3 : Sum (page 113021) 0 70 3498 := join (a:=0) (n:=32) (m:=38) (z:=8120) (w:=(-4622)) p113021x0_1 p113021x1_3
private theorem r113021 : Mixed 113021 113022 := rect_one (certify (K:=123) (blocks:=70) (s:=(-176)) (t:=3498) (by decide +kernel) s113021x0_1 p113021x0_3 (by decide +kernel))
private theorem g113021 : Mixed 113022 113023 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s113023x0_1 : Sum (candidate 113023) 1 123 (-176) := checked (by decide +kernel)
private theorem p113023x0_1 : Sum (page 113023) 0 32 8111 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113023x1_2 : Sum (page 113023) 32 32 (-6511) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113023x2_3 : Sum (page 113023) 64 6 1898 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113023x1_3 : Sum (page 113023) 32 38 (-4613) := join (a:=32) (n:=32) (m:=6) (z:=(-6511)) (w:=1898) p113023x1_2 p113023x2_3
private theorem p113023x0_3 : Sum (page 113023) 0 70 3498 := join (a:=0) (n:=32) (m:=38) (z:=8111) (w:=(-4613)) p113023x0_1 p113023x1_3
private theorem r113023 : Mixed 113023 113024 := rect_one (certify (K:=123) (blocks:=70) (s:=(-176)) (t:=3498) (by decide +kernel) s113023x0_1 p113023x0_3 (by decide +kernel))
private theorem g113023 : Mixed 113024 113027 := from_sparse (skip_interval (n:=3) (w:=0x80680) (by decide +kernel))
private theorem s113027x0_1 : Sum (candidate 113027) 1 123 (-175) := checked (by decide +kernel)
private theorem p113027x0_1 : Sum (page 113027) 0 32 8112 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113027x1_2 : Sum (page 113027) 32 32 (-6509) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113027x2_3 : Sum (page 113027) 64 6 1894 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113027x1_3 : Sum (page 113027) 32 38 (-4615) := join (a:=32) (n:=32) (m:=6) (z:=(-6509)) (w:=1894) p113027x1_2 p113027x2_3
private theorem p113027x0_3 : Sum (page 113027) 0 70 3497 := join (a:=0) (n:=32) (m:=38) (z:=8112) (w:=(-4615)) p113027x0_1 p113027x1_3
private theorem r113027 : Mixed 113027 113028 := rect_one (certify (K:=123) (blocks:=70) (s:=(-175)) (t:=3497) (by decide +kernel) s113027x0_1 p113027x0_3 (by decide +kernel))
private theorem g113027 : Mixed 113028 113039 := from_sparse (skip_interval (n:=11) (w:=0x80604028082208048080e04) (by decide +kernel))
private theorem s113039x0_1 : Sum (candidate 113039) 1 123 (-187) := checked (by decide +kernel)
private theorem p113039x0_1 : Sum (page 113039) 0 32 8123 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113039x1_2 : Sum (page 113039) 32 32 (-6522) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113039x2_3 : Sum (page 113039) 64 6 1908 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113039x1_3 : Sum (page 113039) 32 38 (-4614) := join (a:=32) (n:=32) (m:=6) (z:=(-6522)) (w:=1908) p113039x1_2 p113039x2_3
private theorem p113039x0_3 : Sum (page 113039) 0 70 3509 := join (a:=0) (n:=32) (m:=38) (z:=8123) (w:=(-4614)) p113039x0_1 p113039x1_3
private theorem r113039 : Mixed 113039 113040 := rect_one (certify (K:=123) (blocks:=70) (s:=(-187)) (t:=3509) (by decide +kernel) s113039x0_1 p113039x0_3 (by decide +kernel))
private theorem g113039 : Mixed 113040 113041 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s113041x0_1 : Sum (candidate 113041) 1 123 (-169) := checked (by decide +kernel)
private theorem p113041x0_1 : Sum (page 113041) 0 32 8108 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113041x1_2 : Sum (page 113041) 32 32 (-6528) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113041x2_3 : Sum (page 113041) 64 6 1911 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113041x1_3 : Sum (page 113041) 32 38 (-4617) := join (a:=32) (n:=32) (m:=6) (z:=(-6528)) (w:=1911) p113041x1_2 p113041x2_3
private theorem p113041x0_3 : Sum (page 113041) 0 70 3491 := join (a:=0) (n:=32) (m:=38) (z:=8108) (w:=(-4617)) p113041x0_1 p113041x1_3
private theorem r113041 : Mixed 113041 113042 := rect_one (certify (K:=123) (blocks:=70) (s:=(-169)) (t:=3491) (by decide +kernel) s113041x0_1 p113041x0_3 (by decide +kernel))
private theorem g113041 : Mixed 113042 113051 := from_sparse (skip_interval (n:=9) (w:=0x20d8201602028100602) (by decide +kernel))
private theorem s113051x0_1 : Sum (candidate 113051) 1 123 (-214) := checked (by decide +kernel)
private theorem p113051x0_1 : Sum (page 113051) 0 32 8123 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113051x1_2 : Sum (page 113051) 32 32 (-6508) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113051x2_3 : Sum (page 113051) 64 6 1921 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113051x1_3 : Sum (page 113051) 32 38 (-4587) := join (a:=32) (n:=32) (m:=6) (z:=(-6508)) (w:=1921) p113051x1_2 p113051x2_3
private theorem p113051x0_3 : Sum (page 113051) 0 70 3536 := join (a:=0) (n:=32) (m:=38) (z:=8123) (w:=(-4587)) p113051x0_1 p113051x1_3
private theorem r113051 : Mixed 113051 113052 := rect_one (certify (K:=123) (blocks:=70) (s:=(-214)) (t:=3536) (by decide +kernel) s113051x0_1 p113051x0_3 (by decide +kernel))
private theorem g113051 : Mixed 113052 113063 := from_sparse (skip_interval (n:=11) (w:=0x80604538080e20018090604) (by decide +kernel))
private theorem s113063x0_1 : Sum (candidate 113063) 1 123 (-195) := checked (by decide +kernel)
private theorem p113063x0_1 : Sum (page 113063) 0 32 8098 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113063x1_2 : Sum (page 113063) 32 32 (-6504) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113063x2_3 : Sum (page 113063) 64 6 1923 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113063x1_3 : Sum (page 113063) 32 38 (-4581) := join (a:=32) (n:=32) (m:=6) (z:=(-6504)) (w:=1923) p113063x1_2 p113063x2_3
private theorem p113063x0_3 : Sum (page 113063) 0 70 3517 := join (a:=0) (n:=32) (m:=38) (z:=8098) (w:=(-4581)) p113063x0_1 p113063x1_3
private theorem r113063 : Mixed 113063 113064 := rect_one (certify (K:=123) (blocks:=70) (s:=(-195)) (t:=3517) (by decide +kernel) s113063x0_1 p113063x0_3 (by decide +kernel))
private theorem g113063 : Mixed 113064 113081 := from_sparse (skip_interval (n:=17) (w:=0x80180892040c8080610038081604048080a08) (by decide +kernel))
private theorem s113081x0_1 : Sum (candidate 113081) 1 123 (-171) := checked (by decide +kernel)
private theorem p113081x0_1 : Sum (page 113081) 0 32 8058 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113081x1_2 : Sum (page 113081) 32 32 (-6490) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113081x2_3 : Sum (page 113081) 64 6 1925 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113081x1_3 : Sum (page 113081) 32 38 (-4565) := join (a:=32) (n:=32) (m:=6) (z:=(-6490)) (w:=1925) p113081x1_2 p113081x2_3
private theorem p113081x0_3 : Sum (page 113081) 0 70 3493 := join (a:=0) (n:=32) (m:=38) (z:=8058) (w:=(-4565)) p113081x0_1 p113081x1_3
private theorem r113081 : Mixed 113081 113082 := rect_one (certify (K:=123) (blocks:=70) (s:=(-171)) (t:=3493) (by decide +kernel) s113081x0_1 p113081x0_3 (by decide +kernel))
private theorem g113081 : Mixed 113082 113083 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s113083x0_1 : Sum (candidate 113083) 1 123 (-177) := checked (by decide +kernel)
private theorem p113083x0_1 : Sum (page 113083) 0 32 8061 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113083x1_2 : Sum (page 113083) 32 32 (-6483) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113083x2_3 : Sum (page 113083) 64 6 1921 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113083x1_3 : Sum (page 113083) 32 38 (-4562) := join (a:=32) (n:=32) (m:=6) (z:=(-6483)) (w:=1921) p113083x1_2 p113083x2_3
private theorem p113083x0_3 : Sum (page 113083) 0 70 3499 := join (a:=0) (n:=32) (m:=38) (z:=8061) (w:=(-4562)) p113083x0_1 p113083x1_3
private theorem r113083 : Mixed 113083 113084 := rect_one (certify (K:=123) (blocks:=70) (s:=(-177)) (t:=3499) (by decide +kernel) s113083x0_1 p113083x0_3 (by decide +kernel))
private theorem g113083 : Mixed 113084 113089 := from_sparse (skip_interval (n:=5) (w:=0x40068081204) (by decide +kernel))
private theorem s113089x0_1 : Sum (candidate 113089) 1 123 (-185) := checked (by decide +kernel)
private theorem p113089x0_1 : Sum (page 113089) 0 32 8073 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113089x1_2 : Sum (page 113089) 32 32 (-6486) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113089x2_3 : Sum (page 113089) 64 6 1920 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113089x1_3 : Sum (page 113089) 32 38 (-4566) := join (a:=32) (n:=32) (m:=6) (z:=(-6486)) (w:=1920) p113089x1_2 p113089x2_3
private theorem p113089x0_3 : Sum (page 113089) 0 70 3507 := join (a:=0) (n:=32) (m:=38) (z:=8073) (w:=(-4566)) p113089x0_1 p113089x1_3
private theorem r113089 : Mixed 113089 113090 := rect_one (certify (K:=123) (blocks:=70) (s:=(-185)) (t:=3507) (by decide +kernel) s113089x0_1 p113089x0_3 (by decide +kernel))
private theorem g113089 : Mixed 113090 113093 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s113093x0_1 : Sum (candidate 113093) 1 123 (-196) := checked (by decide +kernel)
private theorem p113093x0_1 : Sum (page 113093) 0 32 8090 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113093x1_2 : Sum (page 113093) 32 32 (-6491) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113093x2_3 : Sum (page 113093) 64 6 1919 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113093x1_3 : Sum (page 113093) 32 38 (-4572) := join (a:=32) (n:=32) (m:=6) (z:=(-6491)) (w:=1919) p113093x1_2 p113093x2_3
private theorem p113093x0_3 : Sum (page 113093) 0 70 3518 := join (a:=0) (n:=32) (m:=38) (z:=8090) (w:=(-4572)) p113093x0_1 p113093x1_3
private theorem r113093 : Mixed 113093 113094 := rect_one (certify (K:=123) (blocks:=70) (s:=(-196)) (t:=3518) (by decide +kernel) s113093x0_1 p113093x0_3 (by decide +kernel))
private theorem g113093 : Mixed 113094 113111 := from_sparse (skip_interval (n:=17) (w:=0x2018102602028403602088100e02018200a02) (by decide +kernel))
private theorem s113111x0_1 : Sum (candidate 113111) 1 123 (-236) := checked (by decide +kernel)
private theorem p113111x0_1 : Sum (page 113111) 0 32 8116 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113111x1_2 : Sum (page 113111) 32 32 (-6465) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113111x2_3 : Sum (page 113111) 64 6 1907 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113111x1_3 : Sum (page 113111) 32 38 (-4558) := join (a:=32) (n:=32) (m:=6) (z:=(-6465)) (w:=1907) p113111x1_2 p113111x2_3
private theorem p113111x0_3 : Sum (page 113111) 0 70 3558 := join (a:=0) (n:=32) (m:=38) (z:=8116) (w:=(-4558)) p113111x0_1 p113111x1_3
private theorem r113111 : Mixed 113111 113112 := rect_one (certify (K:=123) (blocks:=70) (s:=(-236)) (t:=3558) (by decide +kernel) s113111x0_1 p113111x0_3 (by decide +kernel))
private theorem g113111 : Mixed 113112 113117 := from_sparse (skip_interval (n:=5) (w:=0x4018080e08) (by decide +kernel))
private theorem s113117x0_1 : Sum (candidate 113117) 1 123 (-228) := checked (by decide +kernel)
private theorem p113117x0_1 : Sum (page 113117) 0 32 8113 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113117x1_2 : Sum (page 113117) 32 32 (-6468) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113117x2_3 : Sum (page 113117) 64 6 1905 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113117x1_3 : Sum (page 113117) 32 38 (-4563) := join (a:=32) (n:=32) (m:=6) (z:=(-6468)) (w:=1905) p113117x1_2 p113117x2_3
private theorem p113117x0_3 : Sum (page 113117) 0 70 3550 := join (a:=0) (n:=32) (m:=38) (z:=8113) (w:=(-4563)) p113117x0_1 p113117x1_3
private theorem r113117 : Mixed 113117 113118 := rect_one (certify (K:=123) (blocks:=70) (s:=(-228)) (t:=3550) (by decide +kernel) s113117x0_1 p113117x0_3 (by decide +kernel))
private theorem g113117 : Mixed 113118 113123 := from_sparse (skip_interval (n:=5) (w:=0x2048803e02) (by decide +kernel))
private theorem s113123x0_1 : Sum (candidate 113123) 1 123 (-207) := checked (by decide +kernel)
private theorem p113123x0_1 : Sum (page 113123) 0 32 8121 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113123x1_2 : Sum (page 113123) 32 32 (-6495) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113123x2_3 : Sum (page 113123) 64 6 1903 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113123x1_3 : Sum (page 113123) 32 38 (-4592) := join (a:=32) (n:=32) (m:=6) (z:=(-6495)) (w:=1903) p113123x1_2 p113123x2_3
private theorem p113123x0_3 : Sum (page 113123) 0 70 3529 := join (a:=0) (n:=32) (m:=38) (z:=8121) (w:=(-4592)) p113123x0_1 p113123x1_3
private theorem r113123 : Mixed 113123 113124 := rect_one (certify (K:=123) (blocks:=70) (s:=(-207)) (t:=3529) (by decide +kernel) s113123x0_1 p113123x0_3 (by decide +kernel))
private theorem g113123 : Mixed 113124 113131 := from_sparse (skip_interval (n:=7) (w:=0x83a08018096a04) (by decide +kernel))
private theorem s113131x0_1 : Sum (candidate 113131) 1 123 (-214) := checked (by decide +kernel)
private theorem p113131x0_1 : Sum (page 113131) 0 32 8141 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113131x1_2 : Sum (page 113131) 32 32 (-6509) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113131x2_3 : Sum (page 113131) 64 6 1904 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113131x1_3 : Sum (page 113131) 32 38 (-4605) := join (a:=32) (n:=32) (m:=6) (z:=(-6509)) (w:=1904) p113131x1_2 p113131x2_3
private theorem p113131x0_3 : Sum (page 113131) 0 70 3536 := join (a:=0) (n:=32) (m:=38) (z:=8141) (w:=(-4605)) p113131x0_1 p113131x1_3
private theorem r113131 : Mixed 113131 113132 := rect_one (certify (K:=123) (blocks:=70) (s:=(-214)) (t:=3536) (by decide +kernel) s113131x0_1 p113131x0_3 (by decide +kernel))
private theorem g113131 : Mixed 113132 113143 := from_sparse (skip_interval (n:=11) (w:=0x86204048082e10028080604) (by decide +kernel))
private theorem s113143x0_1 : Sum (candidate 113143) 1 123 (-225) := checked (by decide +kernel)
private theorem p113143x0_1 : Sum (page 113143) 0 32 8126 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113143x1_2 : Sum (page 113143) 32 32 (-6484) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113143x2_3 : Sum (page 113143) 64 6 1905 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113143x1_3 : Sum (page 113143) 32 38 (-4579) := join (a:=32) (n:=32) (m:=6) (z:=(-6484)) (w:=1905) p113143x1_2 p113143x2_3
private theorem p113143x0_3 : Sum (page 113143) 0 70 3547 := join (a:=0) (n:=32) (m:=38) (z:=8126) (w:=(-4579)) p113143x0_1 p113143x1_3
private theorem r113143 : Mixed 113143 113144 := rect_one (certify (K:=123) (blocks:=70) (s:=(-225)) (t:=3547) (by decide +kernel) s113143x0_1 p113143x0_3 (by decide +kernel))
private theorem g113143 : Mixed 113144 113147 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s113147x0_1 : Sum (candidate 113147) 1 123 (-242) := checked (by decide +kernel)
private theorem p113147x0_1 : Sum (page 113147) 0 32 8123 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113147x1_2 : Sum (page 113147) 32 32 (-6468) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113147x2_3 : Sum (page 113147) 64 6 1909 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113147x1_3 : Sum (page 113147) 32 38 (-4559) := join (a:=32) (n:=32) (m:=6) (z:=(-6468)) (w:=1909) p113147x1_2 p113147x2_3
private theorem p113147x0_3 : Sum (page 113147) 0 70 3564 := join (a:=0) (n:=32) (m:=38) (z:=8123) (w:=(-4559)) p113147x0_1 p113147x1_3
private theorem r113147 : Mixed 113147 113148 := rect_one (certify (K:=123) (blocks:=70) (s:=(-242)) (t:=3564) (by decide +kernel) s113147x0_1 p113147x0_3 (by decide +kernel))
private theorem g113147 : Mixed 113148 113149 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s113149x0_1 : Sum (candidate 113149) 1 123 (-236) := checked (by decide +kernel)
private theorem p113149x0_1 : Sum (page 113149) 0 32 8120 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113149x1_2 : Sum (page 113149) 32 32 (-6474) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113149x2_3 : Sum (page 113149) 64 6 1912 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113149x1_3 : Sum (page 113149) 32 38 (-4562) := join (a:=32) (n:=32) (m:=6) (z:=(-6474)) (w:=1912) p113149x1_2 p113149x2_3
private theorem p113149x0_3 : Sum (page 113149) 0 70 3558 := join (a:=0) (n:=32) (m:=38) (z:=8120) (w:=(-4562)) p113149x0_1 p113149x1_3
private theorem r113149 : Mixed 113149 113150 := rect_one (certify (K:=123) (blocks:=70) (s:=(-236)) (t:=3558) (by decide +kernel) s113149x0_1 p113149x0_3 (by decide +kernel))
private theorem g113149 : Mixed 113150 113153 := from_sparse (skip_interval (n:=3) (w:=0x3740602) (by decide +kernel))
private theorem s113153x0_1 : Sum (candidate 113153) 1 123 (-226) := checked (by decide +kernel)
private theorem p113153x0_1 : Sum (page 113153) 0 32 8124 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113153x1_2 : Sum (page 113153) 32 32 (-6487) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113153x2_3 : Sum (page 113153) 64 6 1911 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113153x1_3 : Sum (page 113153) 32 38 (-4576) := join (a:=32) (n:=32) (m:=6) (z:=(-6487)) (w:=1911) p113153x1_2 p113153x2_3
private theorem p113153x0_3 : Sum (page 113153) 0 70 3548 := join (a:=0) (n:=32) (m:=38) (z:=8124) (w:=(-4576)) p113153x0_1 p113153x1_3
private theorem r113153 : Mixed 113153 113154 := rect_one (certify (K:=123) (blocks:=70) (s:=(-226)) (t:=3548) (by decide +kernel) s113153x0_1 p113153x0_3 (by decide +kernel))
private theorem g113153 : Mixed 113154 113159 := from_sparse (skip_interval (n:=5) (w:=0x2288100a02) (by decide +kernel))
private theorem s113159x0_1 : Sum (candidate 113159) 1 123 (-200) := checked (by decide +kernel)
private theorem p113159x0_1 : Sum (page 113159) 0 32 8118 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113159x1_2 : Sum (page 113159) 32 32 (-6515) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113159x2_3 : Sum (page 113159) 64 6 1919 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113159x1_3 : Sum (page 113159) 32 38 (-4596) := join (a:=32) (n:=32) (m:=6) (z:=(-6515)) (w:=1919) p113159x1_2 p113159x2_3
private theorem p113159x0_3 : Sum (page 113159) 0 70 3522 := join (a:=0) (n:=32) (m:=38) (z:=8118) (w:=(-4596)) p113159x0_1 p113159x1_3
private theorem r113159 : Mixed 113159 113160 := rect_one (certify (K:=123) (blocks:=70) (s:=(-200)) (t:=3522) (by decide +kernel) s113159x0_1 p113159x0_3 (by decide +kernel))
private theorem g113159 : Mixed 113160 113161 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s113161x0_1 : Sum (candidate 113161) 1 123 (-212) := checked (by decide +kernel)
private theorem p113161x0_1 : Sum (page 113161) 0 32 8124 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113161x1_2 : Sum (page 113161) 32 32 (-6510) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113161x2_3 : Sum (page 113161) 64 6 1920 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113161x1_3 : Sum (page 113161) 32 38 (-4590) := join (a:=32) (n:=32) (m:=6) (z:=(-6510)) (w:=1920) p113161x1_2 p113161x2_3
private theorem p113161x0_3 : Sum (page 113161) 0 70 3534 := join (a:=0) (n:=32) (m:=38) (z:=8124) (w:=(-4590)) p113161x0_1 p113161x1_3
private theorem r113161 : Mixed 113161 113162 := rect_one (certify (K:=123) (blocks:=70) (s:=(-212)) (t:=3534) (by decide +kernel) s113161x0_1 p113161x0_3 (by decide +kernel))
private theorem g113161 : Mixed 113162 113167 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s113167x0_1 : Sum (candidate 113167) 1 123 (-227) := checked (by decide +kernel)
private theorem p113167x0_1 : Sum (page 113167) 0 32 8128 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113167x1_2 : Sum (page 113167) 32 32 (-6503) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113167x2_3 : Sum (page 113167) 64 6 1924 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113167x1_3 : Sum (page 113167) 32 38 (-4579) := join (a:=32) (n:=32) (m:=6) (z:=(-6503)) (w:=1924) p113167x1_2 p113167x2_3
private theorem p113167x0_3 : Sum (page 113167) 0 70 3549 := join (a:=0) (n:=32) (m:=38) (z:=8128) (w:=(-4579)) p113167x0_1 p113167x1_3
private theorem r113167 : Mixed 113167 113168 := rect_one (certify (K:=123) (blocks:=70) (s:=(-227)) (t:=3549) (by decide +kernel) s113167x0_1 p113167x0_3 (by decide +kernel))
private theorem g113167 : Mixed 113168 113171 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s113171x0_1 : Sum (candidate 113171) 1 123 (-209) := checked (by decide +kernel)
private theorem p113171x0_1 : Sum (page 113171) 0 32 8111 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113171x1_2 : Sum (page 113171) 32 32 (-6508) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113171x2_3 : Sum (page 113171) 64 6 1928 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113171x1_3 : Sum (page 113171) 32 38 (-4580) := join (a:=32) (n:=32) (m:=6) (z:=(-6508)) (w:=1928) p113171x1_2 p113171x2_3
private theorem p113171x0_3 : Sum (page 113171) 0 70 3531 := join (a:=0) (n:=32) (m:=38) (z:=8111) (w:=(-4580)) p113171x0_1 p113171x1_3
private theorem r113171 : Mixed 113171 113172 := rect_one (certify (K:=123) (blocks:=70) (s:=(-209)) (t:=3531) (by decide +kernel) s113171x0_1 p113171x0_3 (by decide +kernel))
private theorem g113171 : Mixed 113172 113173 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s113173x0_1 : Sum (candidate 113173) 1 123 (-219) := checked (by decide +kernel)
private theorem p113173x0_1 : Sum (page 113173) 0 32 8127 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113173x1_2 : Sum (page 113173) 32 32 (-6511) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113173x2_3 : Sum (page 113173) 64 6 1925 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113173x1_3 : Sum (page 113173) 32 38 (-4586) := join (a:=32) (n:=32) (m:=6) (z:=(-6511)) (w:=1925) p113173x1_2 p113173x2_3
private theorem p113173x0_3 : Sum (page 113173) 0 70 3541 := join (a:=0) (n:=32) (m:=38) (z:=8127) (w:=(-4586)) p113173x0_1 p113173x1_3
private theorem r113173 : Mixed 113173 113174 := rect_one (certify (K:=123) (blocks:=70) (s:=(-219)) (t:=3541) (by decide +kernel) s113173x0_1 p113173x0_3 (by decide +kernel))
private theorem g113173 : Mixed 113174 113177 := from_sparse (skip_interval (n:=3) (w:=0x201202) (by decide +kernel))
private theorem s113177x0_1 : Sum (candidate 113177) 1 123 (-218) := checked (by decide +kernel)
private theorem p113177x0_1 : Sum (page 113177) 0 32 8140 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113177x1_2 : Sum (page 113177) 32 32 (-6528) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113177x2_3 : Sum (page 113177) 64 6 1928 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113177x1_3 : Sum (page 113177) 32 38 (-4600) := join (a:=32) (n:=32) (m:=6) (z:=(-6528)) (w:=1928) p113177x1_2 p113177x2_3
private theorem p113177x0_3 : Sum (page 113177) 0 70 3540 := join (a:=0) (n:=32) (m:=38) (z:=8140) (w:=(-4600)) p113177x0_1 p113177x1_3
private theorem r113177 : Mixed 113177 113178 := rect_one (certify (K:=123) (blocks:=70) (s:=(-218)) (t:=3540) (by decide +kernel) s113177x0_1 p113177x0_3 (by decide +kernel))
private theorem g113177 : Mixed 113178 113189 := from_sparse (skip_interval (n:=11) (w:=0x100602028800e02018101602) (by decide +kernel))
private theorem s113189x0_1 : Sum (candidate 113189) 1 123 (-232) := checked (by decide +kernel)
private theorem p113189x0_1 : Sum (page 113189) 0 32 8118 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113189x1_2 : Sum (page 113189) 32 32 (-6493) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113189x2_3 : Sum (page 113189) 64 6 1929 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113189x1_3 : Sum (page 113189) 32 38 (-4564) := join (a:=32) (n:=32) (m:=6) (z:=(-6493)) (w:=1929) p113189x1_2 p113189x2_3
private theorem p113189x0_3 : Sum (page 113189) 0 70 3554 := join (a:=0) (n:=32) (m:=38) (z:=8118) (w:=(-4564)) p113189x0_1 p113189x1_3
private theorem r113189 : Mixed 113189 113190 := rect_one (certify (K:=123) (blocks:=70) (s:=(-232)) (t:=3554) (by decide +kernel) s113189x0_1 p113189x0_3 (by decide +kernel))
private theorem g113189 : Mixed 113190 113209 := from_sparse (skip_interval (n:=19) (w:=0x209e02018102202058400602038100a02048201a02) (by decide +kernel))
private theorem s113209x0_1 : Sum (candidate 113209) 1 123 (-263) := checked (by decide +kernel)
private theorem p113209x0_1 : Sum (page 113209) 0 32 8181 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113209x1_2 : Sum (page 113209) 32 32 (-6528) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113209x2_3 : Sum (page 113209) 64 6 1932 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113209x1_3 : Sum (page 113209) 32 38 (-4596) := join (a:=32) (n:=32) (m:=6) (z:=(-6528)) (w:=1932) p113209x1_2 p113209x2_3
private theorem p113209x0_3 : Sum (page 113209) 0 70 3585 := join (a:=0) (n:=32) (m:=38) (z:=8181) (w:=(-4596)) p113209x0_1 p113209x1_3
private theorem r113209 : Mixed 113209 113210 := rect_one (certify (K:=123) (blocks:=70) (s:=(-263)) (t:=3585) (by decide +kernel) s113209x0_1 p113209x0_3 (by decide +kernel))
private theorem g113209 : Mixed 113210 113213 := from_sparse (skip_interval (n:=3) (w:=0x103602) (by decide +kernel))
private theorem s113213x0_1 : Sum (candidate 113213) 1 123 (-273) := checked (by decide +kernel)
private theorem p113213x0_1 : Sum (page 113213) 0 32 8215 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113213x1_2 : Sum (page 113213) 32 32 (-6550) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113213x2_3 : Sum (page 113213) 64 6 1930 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113213x1_3 : Sum (page 113213) 32 38 (-4620) := join (a:=32) (n:=32) (m:=6) (z:=(-6550)) (w:=1930) p113213x1_2 p113213x2_3
private theorem p113213x0_3 : Sum (page 113213) 0 70 3595 := join (a:=0) (n:=32) (m:=38) (z:=8215) (w:=(-4620)) p113213x0_1 p113213x1_3
private theorem r113213 : Mixed 113213 113214 := rect_one (certify (K:=123) (blocks:=70) (s:=(-273)) (t:=3595) (by decide +kernel) s113213x0_1 p113213x0_3 (by decide +kernel))
private theorem g113213 : Mixed 113214 113227 := from_sparse (skip_interval (n:=13) (w:=0x20c8200602098105602019000a02) (by decide +kernel))
private theorem s113227x0_1 : Sum (candidate 113227) 1 123 (-238) := checked (by decide +kernel)
private theorem p113227x0_1 : Sum (page 113227) 0 32 8198 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113227x1_2 : Sum (page 113227) 32 32 (-6561) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113227x2_3 : Sum (page 113227) 64 6 1923 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113227x1_3 : Sum (page 113227) 32 38 (-4638) := join (a:=32) (n:=32) (m:=6) (z:=(-6561)) (w:=1923) p113227x1_2 p113227x2_3
private theorem p113227x0_3 : Sum (page 113227) 0 70 3560 := join (a:=0) (n:=32) (m:=38) (z:=8198) (w:=(-4638)) p113227x0_1 p113227x1_3
private theorem r113227 : Mixed 113227 113228 := rect_one (certify (K:=123) (blocks:=70) (s:=(-238)) (t:=3560) (by decide +kernel) s113227x0_1 p113227x0_3 (by decide +kernel))
private theorem g113227 : Mixed 113228 113233 := from_sparse (skip_interval (n:=5) (w:=0x10638081204) (by decide +kernel))
private theorem s113233x0_1 : Sum (candidate 113233) 1 123 (-249) := checked (by decide +kernel)
private theorem p113233x0_1 : Sum (page 113233) 0 32 8206 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113233x1_2 : Sum (page 113233) 32 32 (-6548) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113233x2_3 : Sum (page 113233) 64 6 1913 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113233x1_3 : Sum (page 113233) 32 38 (-4635) := join (a:=32) (n:=32) (m:=6) (z:=(-6548)) (w:=1913) p113233x1_2 p113233x2_3
private theorem p113233x0_3 : Sum (page 113233) 0 70 3571 := join (a:=0) (n:=32) (m:=38) (z:=8206) (w:=(-4635)) p113233x0_1 p113233x1_3
private theorem r113233 : Mixed 113233 113234 := rect_one (certify (K:=123) (blocks:=70) (s:=(-249)) (t:=3571) (by decide +kernel) s113233x0_1 p113233x0_3 (by decide +kernel))
private theorem g113233 : Mixed 113234 113279 := from_sparse (skip_interval (n:=45) (w:=0x2018103202718200602068100e020d8417e021a8100602128200a0201810da02868801202028101a02018206202088100602) (by decide +kernel))
private theorem s113279x0_1 : Sum (candidate 113279) 1 123 (-207) := checked (by decide +kernel)
private theorem p113279x0_1 : Sum (page 113279) 0 32 8155 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113279x1_2 : Sum (page 113279) 32 32 (-6528) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113279x2_3 : Sum (page 113279) 64 6 1902 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113279x1_3 : Sum (page 113279) 32 38 (-4626) := join (a:=32) (n:=32) (m:=6) (z:=(-6528)) (w:=1902) p113279x1_2 p113279x2_3
private theorem p113279x0_3 : Sum (page 113279) 0 70 3529 := join (a:=0) (n:=32) (m:=38) (z:=8155) (w:=(-4626)) p113279x0_1 p113279x1_3
private theorem r113279 : Mixed 113279 113280 := rect_one (certify (K:=123) (blocks:=70) (s:=(-207)) (t:=3529) (by decide +kernel) s113279x0_1 p113279x0_3 (by decide +kernel))
private theorem g113279 : Mixed 113280 113287 := from_sparse (skip_interval (n:=7) (w:=0x80a04048080e80) (by decide +kernel))
private theorem s113287x0_1 : Sum (candidate 113287) 1 123 (-202) := checked (by decide +kernel)
private theorem p113287x0_1 : Sum (page 113287) 0 32 8128 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113287x1_2 : Sum (page 113287) 32 32 (-6507) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113287x2_3 : Sum (page 113287) 64 6 1903 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113287x1_3 : Sum (page 113287) 32 38 (-4604) := join (a:=32) (n:=32) (m:=6) (z:=(-6507)) (w:=1903) p113287x1_2 p113287x2_3
private theorem p113287x0_3 : Sum (page 113287) 0 70 3524 := join (a:=0) (n:=32) (m:=38) (z:=8128) (w:=(-4604)) p113287x0_1 p113287x1_3
private theorem r113287 : Mixed 113287 113288 := rect_one (certify (K:=123) (blocks:=70) (s:=(-202)) (t:=3524) (by decide +kernel) s113287x0_1 p113287x0_3 (by decide +kernel))
private theorem g113287 : Mixed 113288 113327 := from_sparse (skip_interval (n:=39) (w:=0x80604038081a08288085e04028080620058080e04018080a080e80812044480826100180a2a04608080608) (by decide +kernel))
private theorem s113327x0_1 : Sum (candidate 113327) 1 123 (-142) := checked (by decide +kernel)
private theorem p113327x0_1 : Sum (page 113327) 0 32 8059 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113327x1_2 : Sum (page 113327) 32 32 (-6502) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113327x2_3 : Sum (page 113327) 64 6 1907 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113327x1_3 : Sum (page 113327) 32 38 (-4595) := join (a:=32) (n:=32) (m:=6) (z:=(-6502)) (w:=1907) p113327x1_2 p113327x2_3
private theorem p113327x0_3 : Sum (page 113327) 0 70 3464 := join (a:=0) (n:=32) (m:=38) (z:=8059) (w:=(-4595)) p113327x0_1 p113327x1_3
private theorem r113327 : Mixed 113327 113328 := rect_one (certify (K:=123) (blocks:=70) (s:=(-142)) (t:=3464) (by decide +kernel) s113327x0_1 p113327x0_3 (by decide +kernel))
private theorem g113327 : Mixed 113328 113329 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s113329x0_1 : Sum (candidate 113329) 1 123 (-155) := checked (by decide +kernel)
private theorem p113329x0_1 : Sum (page 113329) 0 32 8066 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113329x1_2 : Sum (page 113329) 32 32 (-6495) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113329x2_3 : Sum (page 113329) 64 6 1906 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p113329x1_3 : Sum (page 113329) 32 38 (-4589) := join (a:=32) (n:=32) (m:=6) (z:=(-6495)) (w:=1906) p113329x1_2 p113329x2_3
private theorem p113329x0_3 : Sum (page 113329) 0 70 3477 := join (a:=0) (n:=32) (m:=38) (z:=8066) (w:=(-4589)) p113329x0_1 p113329x1_3
private theorem r113329 : Mixed 113329 113330 := rect_one (certify (K:=123) (blocks:=70) (s:=(-155)) (t:=3477) (by decide +kernel) s113329x0_1 p113329x0_3 (by decide +kernel))
private theorem g113329 : Mixed 113330 113341 := from_sparse (skip_interval (n:=11) (w:=0x102202048200a02058100602) (by decide +kernel))
private theorem h0_1 : Mixed 112877 112878 := r112877
private theorem h1_2 : Mixed 112878 112901 := g112877
private theorem h2_3 : Mixed 112901 112902 := r112901
private theorem h1_3 : Mixed 112878 112902 := mixed_join (b:=112901) h1_2 h2_3
private theorem h0_3 : Mixed 112877 112902 := mixed_join (b:=112878) h0_1 h1_3
private theorem h3_4 : Mixed 112902 112909 := g112901
private theorem h4_5 : Mixed 112909 112910 := r112909
private theorem h5_6 : Mixed 112910 112913 := g112909
private theorem h4_6 : Mixed 112909 112913 := mixed_join (b:=112910) h4_5 h5_6
private theorem h3_6 : Mixed 112902 112913 := mixed_join (b:=112909) h3_4 h4_6
private theorem h0_6 : Mixed 112877 112913 := mixed_join (b:=112902) h0_3 h3_6
private theorem h6_7 : Mixed 112913 112914 := r112913
private theorem h7_8 : Mixed 112914 112919 := g112913
private theorem h8_9 : Mixed 112919 112920 := r112919
private theorem h7_9 : Mixed 112914 112920 := mixed_join (b:=112919) h7_8 h8_9
private theorem h6_9 : Mixed 112913 112920 := mixed_join (b:=112914) h6_7 h7_9
private theorem h9_10 : Mixed 112920 112921 := g112919
private theorem h10_11 : Mixed 112921 112922 := r112921
private theorem h11_12 : Mixed 112922 112927 := g112921
private theorem h10_12 : Mixed 112921 112927 := mixed_join (b:=112922) h10_11 h11_12
private theorem h9_12 : Mixed 112920 112927 := mixed_join (b:=112921) h9_10 h10_12
private theorem h6_12 : Mixed 112913 112927 := mixed_join (b:=112920) h6_9 h9_12
private theorem h0_12 : Mixed 112877 112927 := mixed_join (b:=112913) h0_6 h6_12
private theorem h12_13 : Mixed 112927 112928 := r112927
private theorem h13_14 : Mixed 112928 112939 := g112927
private theorem h14_15 : Mixed 112939 112940 := r112939
private theorem h13_15 : Mixed 112928 112940 := mixed_join (b:=112939) h13_14 h14_15
private theorem h12_15 : Mixed 112927 112940 := mixed_join (b:=112928) h12_13 h13_15
private theorem h15_16 : Mixed 112940 112951 := g112939
private theorem h16_17 : Mixed 112951 112952 := r112951
private theorem h17_18 : Mixed 112952 112967 := g112951
private theorem h16_18 : Mixed 112951 112967 := mixed_join (b:=112952) h16_17 h17_18
private theorem h15_18 : Mixed 112940 112967 := mixed_join (b:=112951) h15_16 h16_18
private theorem h12_18 : Mixed 112927 112967 := mixed_join (b:=112940) h12_15 h15_18
private theorem h18_19 : Mixed 112967 112968 := r112967
private theorem h19_20 : Mixed 112968 112979 := g112967
private theorem h20_21 : Mixed 112979 112980 := r112979
private theorem h19_21 : Mixed 112968 112980 := mixed_join (b:=112979) h19_20 h20_21
private theorem h18_21 : Mixed 112967 112980 := mixed_join (b:=112968) h18_19 h19_21
private theorem h21_22 : Mixed 112980 112997 := g112979
private theorem h22_23 : Mixed 112997 112998 := r112997
private theorem h23_24 : Mixed 112998 113011 := g112997
private theorem h22_24 : Mixed 112997 113011 := mixed_join (b:=112998) h22_23 h23_24
private theorem h21_24 : Mixed 112980 113011 := mixed_join (b:=112997) h21_22 h22_24
private theorem h18_24 : Mixed 112967 113011 := mixed_join (b:=112980) h18_21 h21_24
private theorem h12_24 : Mixed 112927 113011 := mixed_join (b:=112967) h12_18 h18_24
private theorem h0_24 : Mixed 112877 113011 := mixed_join (b:=112927) h0_12 h12_24
private theorem h24_25 : Mixed 113011 113012 := r113011
private theorem h25_26 : Mixed 113012 113017 := g113011
private theorem h26_27 : Mixed 113017 113018 := r113017
private theorem h25_27 : Mixed 113012 113018 := mixed_join (b:=113017) h25_26 h26_27
private theorem h24_27 : Mixed 113011 113018 := mixed_join (b:=113012) h24_25 h25_27
private theorem h27_28 : Mixed 113018 113021 := g113017
private theorem h28_29 : Mixed 113021 113022 := r113021
private theorem h29_30 : Mixed 113022 113023 := g113021
private theorem h28_30 : Mixed 113021 113023 := mixed_join (b:=113022) h28_29 h29_30
private theorem h27_30 : Mixed 113018 113023 := mixed_join (b:=113021) h27_28 h28_30
private theorem h24_30 : Mixed 113011 113023 := mixed_join (b:=113018) h24_27 h27_30
private theorem h30_31 : Mixed 113023 113024 := r113023
private theorem h31_32 : Mixed 113024 113027 := g113023
private theorem h32_33 : Mixed 113027 113028 := r113027
private theorem h31_33 : Mixed 113024 113028 := mixed_join (b:=113027) h31_32 h32_33
private theorem h30_33 : Mixed 113023 113028 := mixed_join (b:=113024) h30_31 h31_33
private theorem h33_34 : Mixed 113028 113039 := g113027
private theorem h34_35 : Mixed 113039 113040 := r113039
private theorem h35_36 : Mixed 113040 113041 := g113039
private theorem h34_36 : Mixed 113039 113041 := mixed_join (b:=113040) h34_35 h35_36
private theorem h33_36 : Mixed 113028 113041 := mixed_join (b:=113039) h33_34 h34_36
private theorem h30_36 : Mixed 113023 113041 := mixed_join (b:=113028) h30_33 h33_36
private theorem h24_36 : Mixed 113011 113041 := mixed_join (b:=113023) h24_30 h30_36
private theorem h36_37 : Mixed 113041 113042 := r113041
private theorem h37_38 : Mixed 113042 113051 := g113041
private theorem h38_39 : Mixed 113051 113052 := r113051
private theorem h37_39 : Mixed 113042 113052 := mixed_join (b:=113051) h37_38 h38_39
private theorem h36_39 : Mixed 113041 113052 := mixed_join (b:=113042) h36_37 h37_39
private theorem h39_40 : Mixed 113052 113063 := g113051
private theorem h40_41 : Mixed 113063 113064 := r113063
private theorem h41_42 : Mixed 113064 113081 := g113063
private theorem h40_42 : Mixed 113063 113081 := mixed_join (b:=113064) h40_41 h41_42
private theorem h39_42 : Mixed 113052 113081 := mixed_join (b:=113063) h39_40 h40_42
private theorem h36_42 : Mixed 113041 113081 := mixed_join (b:=113052) h36_39 h39_42
private theorem h42_43 : Mixed 113081 113082 := r113081
private theorem h43_44 : Mixed 113082 113083 := g113081
private theorem h44_45 : Mixed 113083 113084 := r113083
private theorem h43_45 : Mixed 113082 113084 := mixed_join (b:=113083) h43_44 h44_45
private theorem h42_45 : Mixed 113081 113084 := mixed_join (b:=113082) h42_43 h43_45
private theorem h45_46 : Mixed 113084 113089 := g113083
private theorem h46_47 : Mixed 113089 113090 := r113089
private theorem h47_48 : Mixed 113090 113093 := g113089
private theorem h46_48 : Mixed 113089 113093 := mixed_join (b:=113090) h46_47 h47_48
private theorem h45_48 : Mixed 113084 113093 := mixed_join (b:=113089) h45_46 h46_48
private theorem h42_48 : Mixed 113081 113093 := mixed_join (b:=113084) h42_45 h45_48
private theorem h36_48 : Mixed 113041 113093 := mixed_join (b:=113081) h36_42 h42_48
private theorem h24_48 : Mixed 113011 113093 := mixed_join (b:=113041) h24_36 h36_48
private theorem h0_48 : Mixed 112877 113093 := mixed_join (b:=113011) h0_24 h24_48
private theorem h48_49 : Mixed 113093 113094 := r113093
private theorem h49_50 : Mixed 113094 113111 := g113093
private theorem h50_51 : Mixed 113111 113112 := r113111
private theorem h49_51 : Mixed 113094 113112 := mixed_join (b:=113111) h49_50 h50_51
private theorem h48_51 : Mixed 113093 113112 := mixed_join (b:=113094) h48_49 h49_51
private theorem h51_52 : Mixed 113112 113117 := g113111
private theorem h52_53 : Mixed 113117 113118 := r113117
private theorem h53_54 : Mixed 113118 113123 := g113117
private theorem h52_54 : Mixed 113117 113123 := mixed_join (b:=113118) h52_53 h53_54
private theorem h51_54 : Mixed 113112 113123 := mixed_join (b:=113117) h51_52 h52_54
private theorem h48_54 : Mixed 113093 113123 := mixed_join (b:=113112) h48_51 h51_54
private theorem h54_55 : Mixed 113123 113124 := r113123
private theorem h55_56 : Mixed 113124 113131 := g113123
private theorem h56_57 : Mixed 113131 113132 := r113131
private theorem h55_57 : Mixed 113124 113132 := mixed_join (b:=113131) h55_56 h56_57
private theorem h54_57 : Mixed 113123 113132 := mixed_join (b:=113124) h54_55 h55_57
private theorem h57_58 : Mixed 113132 113143 := g113131
private theorem h58_59 : Mixed 113143 113144 := r113143
private theorem h59_60 : Mixed 113144 113147 := g113143
private theorem h58_60 : Mixed 113143 113147 := mixed_join (b:=113144) h58_59 h59_60
private theorem h57_60 : Mixed 113132 113147 := mixed_join (b:=113143) h57_58 h58_60
private theorem h54_60 : Mixed 113123 113147 := mixed_join (b:=113132) h54_57 h57_60
private theorem h48_60 : Mixed 113093 113147 := mixed_join (b:=113123) h48_54 h54_60
private theorem h60_61 : Mixed 113147 113148 := r113147
private theorem h61_62 : Mixed 113148 113149 := g113147
private theorem h62_63 : Mixed 113149 113150 := r113149
private theorem h61_63 : Mixed 113148 113150 := mixed_join (b:=113149) h61_62 h62_63
private theorem h60_63 : Mixed 113147 113150 := mixed_join (b:=113148) h60_61 h61_63
private theorem h63_64 : Mixed 113150 113153 := g113149
private theorem h64_65 : Mixed 113153 113154 := r113153
private theorem h65_66 : Mixed 113154 113159 := g113153
private theorem h64_66 : Mixed 113153 113159 := mixed_join (b:=113154) h64_65 h65_66
private theorem h63_66 : Mixed 113150 113159 := mixed_join (b:=113153) h63_64 h64_66
private theorem h60_66 : Mixed 113147 113159 := mixed_join (b:=113150) h60_63 h63_66
private theorem h66_67 : Mixed 113159 113160 := r113159
private theorem h67_68 : Mixed 113160 113161 := g113159
private theorem h68_69 : Mixed 113161 113162 := r113161
private theorem h67_69 : Mixed 113160 113162 := mixed_join (b:=113161) h67_68 h68_69
private theorem h66_69 : Mixed 113159 113162 := mixed_join (b:=113160) h66_67 h67_69
private theorem h69_70 : Mixed 113162 113167 := g113161
private theorem h70_71 : Mixed 113167 113168 := r113167
private theorem h71_72 : Mixed 113168 113171 := g113167
private theorem h70_72 : Mixed 113167 113171 := mixed_join (b:=113168) h70_71 h71_72
private theorem h69_72 : Mixed 113162 113171 := mixed_join (b:=113167) h69_70 h70_72
private theorem h66_72 : Mixed 113159 113171 := mixed_join (b:=113162) h66_69 h69_72
private theorem h60_72 : Mixed 113147 113171 := mixed_join (b:=113159) h60_66 h66_72
private theorem h48_72 : Mixed 113093 113171 := mixed_join (b:=113147) h48_60 h60_72
private theorem h72_73 : Mixed 113171 113172 := r113171
private theorem h73_74 : Mixed 113172 113173 := g113171
private theorem h74_75 : Mixed 113173 113174 := r113173
private theorem h73_75 : Mixed 113172 113174 := mixed_join (b:=113173) h73_74 h74_75
private theorem h72_75 : Mixed 113171 113174 := mixed_join (b:=113172) h72_73 h73_75
private theorem h75_76 : Mixed 113174 113177 := g113173
private theorem h76_77 : Mixed 113177 113178 := r113177
private theorem h77_78 : Mixed 113178 113189 := g113177
private theorem h76_78 : Mixed 113177 113189 := mixed_join (b:=113178) h76_77 h77_78
private theorem h75_78 : Mixed 113174 113189 := mixed_join (b:=113177) h75_76 h76_78
private theorem h72_78 : Mixed 113171 113189 := mixed_join (b:=113174) h72_75 h75_78
private theorem h78_79 : Mixed 113189 113190 := r113189
private theorem h79_80 : Mixed 113190 113209 := g113189
private theorem h80_81 : Mixed 113209 113210 := r113209
private theorem h79_81 : Mixed 113190 113210 := mixed_join (b:=113209) h79_80 h80_81
private theorem h78_81 : Mixed 113189 113210 := mixed_join (b:=113190) h78_79 h79_81
private theorem h81_82 : Mixed 113210 113213 := g113209
private theorem h82_83 : Mixed 113213 113214 := r113213
private theorem h83_84 : Mixed 113214 113227 := g113213
private theorem h82_84 : Mixed 113213 113227 := mixed_join (b:=113214) h82_83 h83_84
private theorem h81_84 : Mixed 113210 113227 := mixed_join (b:=113213) h81_82 h82_84
private theorem h78_84 : Mixed 113189 113227 := mixed_join (b:=113210) h78_81 h81_84
private theorem h72_84 : Mixed 113171 113227 := mixed_join (b:=113189) h72_78 h78_84
private theorem h84_85 : Mixed 113227 113228 := r113227
private theorem h85_86 : Mixed 113228 113233 := g113227
private theorem h86_87 : Mixed 113233 113234 := r113233
private theorem h85_87 : Mixed 113228 113234 := mixed_join (b:=113233) h85_86 h86_87
private theorem h84_87 : Mixed 113227 113234 := mixed_join (b:=113228) h84_85 h85_87
private theorem h87_88 : Mixed 113234 113279 := g113233
private theorem h88_89 : Mixed 113279 113280 := r113279
private theorem h89_90 : Mixed 113280 113287 := g113279
private theorem h88_90 : Mixed 113279 113287 := mixed_join (b:=113280) h88_89 h89_90
private theorem h87_90 : Mixed 113234 113287 := mixed_join (b:=113279) h87_88 h88_90
private theorem h84_90 : Mixed 113227 113287 := mixed_join (b:=113234) h84_87 h87_90
private theorem h90_91 : Mixed 113287 113288 := r113287
private theorem h91_92 : Mixed 113288 113327 := g113287
private theorem h92_93 : Mixed 113327 113328 := r113327
private theorem h91_93 : Mixed 113288 113328 := mixed_join (b:=113327) h91_92 h92_93
private theorem h90_93 : Mixed 113287 113328 := mixed_join (b:=113288) h90_91 h91_93
private theorem h93_94 : Mixed 113328 113329 := g113327
private theorem h94_95 : Mixed 113329 113330 := r113329
private theorem h95_96 : Mixed 113330 113341 := g113329
private theorem h94_96 : Mixed 113329 113341 := mixed_join (b:=113330) h94_95 h95_96
private theorem h93_96 : Mixed 113328 113341 := mixed_join (b:=113329) h93_94 h94_96
private theorem h90_96 : Mixed 113287 113341 := mixed_join (b:=113328) h90_93 h93_96
private theorem h84_96 : Mixed 113227 113341 := mixed_join (b:=113287) h84_90 h90_96
private theorem h72_96 : Mixed 113171 113341 := mixed_join (b:=113227) h72_84 h84_96
private theorem h48_96 : Mixed 113093 113341 := mixed_join (b:=113171) h48_72 h72_96
private theorem h0_96 : Mixed 112877 113341 := mixed_join (b:=113093) h0_48 h48_96
public theorem rows : Mixed 112877 113341 := h0_96
end ButheNumeric.Rect.RectGroup225
