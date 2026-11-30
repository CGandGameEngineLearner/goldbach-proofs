module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup244
private theorem s123427x0_1 : Sum (candidate 123427) 1 118 214 := checked (by decide +kernel)
private theorem p123427x0_1 : Sum (page 123427) 0 32 7487 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123427x1_2 : Sum (page 123427) 32 32 (-6094) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123427x2_3 : Sum (page 123427) 64 3 4058 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123427x1_3 : Sum (page 123427) 32 35 (-2036) := join (a:=32) (n:=32) (m:=3) (z:=(-6094)) (w:=4058) p123427x1_2 p123427x2_3
private theorem p123427x0_3 : Sum (page 123427) 0 67 5451 := join (a:=0) (n:=32) (m:=35) (z:=7487) (w:=(-2036)) p123427x0_1 p123427x1_3
private theorem r123427 : Mixed 123427 123428 := rect_one (certify (K:=118) (blocks:=67) (s:=214) (t:=5451) (by decide +kernel) s123427x0_1 p123427x0_3 (by decide +kernel))
private theorem g123427 : Mixed 123428 123433 := from_sparse (skip_interval (n:=5) (w:=0x8188080604) (by decide +kernel))
private theorem s123433x0_1 : Sum (candidate 123433) 1 118 232 := checked (by decide +kernel)
private theorem p123433x0_1 : Sum (page 123433) 0 32 7458 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123433x1_2 : Sum (page 123433) 32 32 (-6078) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123433x2_3 : Sum (page 123433) 64 3 4053 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123433x1_3 : Sum (page 123433) 32 35 (-2025) := join (a:=32) (n:=32) (m:=3) (z:=(-6078)) (w:=4053) p123433x1_2 p123433x2_3
private theorem p123433x0_3 : Sum (page 123433) 0 67 5433 := join (a:=0) (n:=32) (m:=35) (z:=7458) (w:=(-2025)) p123433x0_1 p123433x1_3
private theorem r123433 : Mixed 123433 123434 := rect_one (certify (K:=118) (blocks:=67) (s:=232) (t:=5433) (by decide +kernel) s123433x0_1 p123433x0_3 (by decide +kernel))
private theorem g123433 : Mixed 123434 123439 := from_sparse (skip_interval (n:=5) (w:=0x2088101202) (by decide +kernel))
private theorem s123439x0_1 : Sum (candidate 123439) 1 118 237 := checked (by decide +kernel)
private theorem p123439x0_1 : Sum (page 123439) 0 32 7449 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123439x1_2 : Sum (page 123439) 32 32 (-6074) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123439x2_3 : Sum (page 123439) 64 3 4053 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123439x1_3 : Sum (page 123439) 32 35 (-2021) := join (a:=32) (n:=32) (m:=3) (z:=(-6074)) (w:=4053) p123439x1_2 p123439x2_3
private theorem p123439x0_3 : Sum (page 123439) 0 67 5428 := join (a:=0) (n:=32) (m:=35) (z:=7449) (w:=(-2021)) p123439x0_1 p123439x1_3
private theorem r123439 : Mixed 123439 123440 := rect_one (certify (K:=118) (blocks:=67) (s:=237) (t:=5428) (by decide +kernel) s123439x0_1 p123439x0_3 (by decide +kernel))
private theorem g123439 : Mixed 123440 123449 := from_sparse (skip_interval (n:=9) (w:=0x8018080a04098080610) (by decide +kernel))
private theorem s123449x0_1 : Sum (candidate 123449) 1 118 227 := checked (by decide +kernel)
private theorem p123449x0_1 : Sum (page 123449) 0 32 7448 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123449x1_2 : Sum (page 123449) 32 32 (-6063) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123449x2_3 : Sum (page 123449) 64 3 4053 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123449x1_3 : Sum (page 123449) 32 35 (-2010) := join (a:=32) (n:=32) (m:=3) (z:=(-6063)) (w:=4053) p123449x1_2 p123449x2_3
private theorem p123449x0_3 : Sum (page 123449) 0 67 5438 := join (a:=0) (n:=32) (m:=35) (z:=7448) (w:=(-2010)) p123449x0_1 p123449x1_3
private theorem r123449 : Mixed 123449 123450 := rect_one (certify (K:=118) (blocks:=67) (s:=227) (t:=5438) (by decide +kernel) s123449x0_1 p123449x0_3 (by decide +kernel))
private theorem g123449 : Mixed 123450 123457 := from_sparse (skip_interval (n:=7) (w:=0x1000a02048105202) (by decide +kernel))
private theorem s123457x0_1 : Sum (candidate 123457) 1 118 223 := checked (by decide +kernel)
private theorem p123457x0_1 : Sum (page 123457) 0 32 7438 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123457x1_2 : Sum (page 123457) 32 32 (-6045) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123457x2_3 : Sum (page 123457) 64 3 4049 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123457x1_3 : Sum (page 123457) 32 35 (-1996) := join (a:=32) (n:=32) (m:=3) (z:=(-6045)) (w:=4049) p123457x1_2 p123457x2_3
private theorem p123457x0_3 : Sum (page 123457) 0 67 5442 := join (a:=0) (n:=32) (m:=35) (z:=7438) (w:=(-1996)) p123457x0_1 p123457x1_3
private theorem r123457 : Mixed 123457 123458 := rect_one (certify (K:=118) (blocks:=67) (s:=223) (t:=5442) (by decide +kernel) s123457x0_1 p123457x0_3 (by decide +kernel))
private theorem g123457 : Mixed 123458 123479 := from_sparse (skip_interval (n:=21) (w:=0x2018103202038403602128126e02018229602068100602) (by decide +kernel))
private theorem s123479x0_1 : Sum (candidate 123479) 1 118 211 := checked (by decide +kernel)
private theorem p123479x0_1 : Sum (page 123479) 0 32 7426 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123479x1_2 : Sum (page 123479) 32 32 (-6023) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123479x2_3 : Sum (page 123479) 64 3 4051 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123479x1_3 : Sum (page 123479) 32 35 (-1972) := join (a:=32) (n:=32) (m:=3) (z:=(-6023)) (w:=4051) p123479x1_2 p123479x2_3
private theorem p123479x0_3 : Sum (page 123479) 0 67 5454 := join (a:=0) (n:=32) (m:=35) (z:=7426) (w:=(-1972)) p123479x0_1 p123479x1_3
private theorem r123479 : Mixed 123479 123480 := rect_one (certify (K:=118) (blocks:=67) (s:=211) (t:=5454) (by decide +kernel) s123479x0_1 p123479x0_3 (by decide +kernel))
private theorem g123479 : Mixed 123480 123491 := from_sparse (skip_interval (n:=11) (w:=0x81220038080a04018082608) (by decide +kernel))
private theorem s123491x0_1 : Sum (candidate 123491) 1 118 170 := checked (by decide +kernel)
private theorem p123491x0_1 : Sum (page 123491) 0 32 7446 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123491x1_2 : Sum (page 123491) 32 32 (-6013) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123491x2_3 : Sum (page 123491) 64 3 4062 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123491x1_3 : Sum (page 123491) 32 35 (-1951) := join (a:=32) (n:=32) (m:=3) (z:=(-6013)) (w:=4062) p123491x1_2 p123491x2_3
private theorem p123491x0_3 : Sum (page 123491) 0 67 5495 := join (a:=0) (n:=32) (m:=35) (z:=7446) (w:=(-1951)) p123491x0_1 p123491x1_3
private theorem r123491 : Mixed 123491 123492 := rect_one (certify (K:=118) (blocks:=67) (s:=170) (t:=5495) (by decide +kernel) s123491x0_1 p123491x0_3 (by decide +kernel))
private theorem g123491 : Mixed 123492 123493 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s123493x0_1 : Sum (candidate 123493) 1 118 169 := checked (by decide +kernel)
private theorem p123493x0_1 : Sum (page 123493) 0 32 7436 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123493x1_2 : Sum (page 123493) 32 32 (-6003) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123493x2_3 : Sum (page 123493) 64 3 4063 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123493x1_3 : Sum (page 123493) 32 35 (-1940) := join (a:=32) (n:=32) (m:=3) (z:=(-6003)) (w:=4063) p123493x1_2 p123493x2_3
private theorem p123493x0_3 : Sum (page 123493) 0 67 5496 := join (a:=0) (n:=32) (m:=35) (z:=7436) (w:=(-1940)) p123493x0_1 p123493x1_3
private theorem r123493 : Mixed 123493 123494 := rect_one (certify (K:=118) (blocks:=67) (s:=169) (t:=5496) (by decide +kernel) s123493x0_1 p123493x0_3 (by decide +kernel))
private theorem g123493 : Mixed 123494 123499 := from_sparse (skip_interval (n:=5) (w:=0x2058200602) (by decide +kernel))
private theorem s123499x0_1 : Sum (candidate 123499) 1 118 158 := checked (by decide +kernel)
private theorem p123499x0_1 : Sum (page 123499) 0 32 7442 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123499x1_2 : Sum (page 123499) 32 32 (-5994) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123499x2_3 : Sum (page 123499) 64 3 4059 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123499x1_3 : Sum (page 123499) 32 35 (-1935) := join (a:=32) (n:=32) (m:=3) (z:=(-5994)) (w:=4059) p123499x1_2 p123499x2_3
private theorem p123499x0_3 : Sum (page 123499) 0 67 5507 := join (a:=0) (n:=32) (m:=35) (z:=7442) (w:=(-1935)) p123499x0_1 p123499x1_3
private theorem r123499 : Mixed 123499 123500 := rect_one (certify (K:=118) (blocks:=67) (s:=158) (t:=5507) (by decide +kernel) s123499x0_1 p123499x0_3 (by decide +kernel))
private theorem g123499 : Mixed 123500 123503 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s123503x0_1 : Sum (candidate 123503) 1 118 160 := checked (by decide +kernel)
private theorem p123503x0_1 : Sum (page 123503) 0 32 7438 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123503x1_2 : Sum (page 123503) 32 32 (-5994) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123503x2_3 : Sum (page 123503) 64 3 4061 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123503x1_3 : Sum (page 123503) 32 35 (-1933) := join (a:=32) (n:=32) (m:=3) (z:=(-5994)) (w:=4061) p123503x1_2 p123503x2_3
private theorem p123503x0_3 : Sum (page 123503) 0 67 5505 := join (a:=0) (n:=32) (m:=35) (z:=7438) (w:=(-1933)) p123503x0_1 p123503x1_3
private theorem r123503 : Mixed 123503 123504 := rect_one (certify (K:=118) (blocks:=67) (s:=160) (t:=5505) (by decide +kernel) s123503x0_1 p123503x0_3 (by decide +kernel))
private theorem g123503 : Mixed 123504 123517 := from_sparse (skip_interval (n:=13) (w:=0x40280806080e808e204048080a10) (by decide +kernel))
private theorem s123517x0_1 : Sum (candidate 123517) 1 118 139 := checked (by decide +kernel)
private theorem p123517x0_1 : Sum (page 123517) 0 32 7444 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123517x1_2 : Sum (page 123517) 32 32 (-5980) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123517x2_3 : Sum (page 123517) 64 3 4062 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123517x1_3 : Sum (page 123517) 32 35 (-1918) := join (a:=32) (n:=32) (m:=3) (z:=(-5980)) (w:=4062) p123517x1_2 p123517x2_3
private theorem p123517x0_3 : Sum (page 123517) 0 67 5526 := join (a:=0) (n:=32) (m:=35) (z:=7444) (w:=(-1918)) p123517x0_1 p123517x1_3
private theorem r123517 : Mixed 123517 123518 := rect_one (certify (K:=118) (blocks:=67) (s:=139) (t:=5526) (by decide +kernel) s123517x0_1 p123517x0_3 (by decide +kernel))
private theorem g123517 : Mixed 123518 123527 := from_sparse (skip_interval (n:=9) (w:=0x228810ca024aa000602) (by decide +kernel))
private theorem s123527x0_1 : Sum (candidate 123527) 1 117 70 := checked (by decide +kernel)
private theorem p123527x0_1 : Sum (page 123527) 0 32 7448 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123527x1_2 : Sum (page 123527) 32 32 (-5960) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123527x2_3 : Sum (page 123527) 64 3 4059 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123527x1_3 : Sum (page 123527) 32 35 (-1901) := join (a:=32) (n:=32) (m:=3) (z:=(-5960)) (w:=4059) p123527x1_2 p123527x2_3
private theorem p123527x0_3 : Sum (page 123527) 0 67 5547 := join (a:=0) (n:=32) (m:=35) (z:=7448) (w:=(-1901)) p123527x0_1 p123527x1_3
private theorem r123527 : Mixed 123527 123528 := rect_one (certify (K:=117) (blocks:=67) (s:=70) (t:=5547) (by decide +kernel) s123527x0_1 p123527x0_3 (by decide +kernel))
private theorem g123527 : Mixed 123528 123547 := from_sparse (skip_interval (n:=19) (w:=0x80a0804808f204548080610028082e04018086208) (by decide +kernel))
private theorem s123547x0_1 : Sum (candidate 123547) 1 117 59 := checked (by decide +kernel)
private theorem p123547x0_1 : Sum (page 123547) 0 32 7463 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123547x1_2 : Sum (page 123547) 32 32 (-5968) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123547x2_3 : Sum (page 123547) 64 3 4063 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123547x1_3 : Sum (page 123547) 32 35 (-1905) := join (a:=32) (n:=32) (m:=3) (z:=(-5968)) (w:=4063) p123547x1_2 p123547x2_3
private theorem p123547x0_3 : Sum (page 123547) 0 67 5558 := join (a:=0) (n:=32) (m:=35) (z:=7463) (w:=(-1905)) p123547x0_1 p123547x1_3
private theorem r123547 : Mixed 123547 123548 := rect_one (certify (K:=117) (blocks:=67) (s:=59) (t:=5558) (by decide +kernel) s123547x0_1 p123547x0_3 (by decide +kernel))
private theorem g123547 : Mixed 123548 123551 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s123551x0_1 : Sum (candidate 123551) 1 117 58 := checked (by decide +kernel)
private theorem p123551x0_1 : Sum (page 123551) 0 32 7477 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123551x1_2 : Sum (page 123551) 32 32 (-5979) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123551x2_3 : Sum (page 123551) 64 3 4061 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123551x1_3 : Sum (page 123551) 32 35 (-1918) := join (a:=32) (n:=32) (m:=3) (z:=(-5979)) (w:=4061) p123551x1_2 p123551x2_3
private theorem p123551x0_3 : Sum (page 123551) 0 67 5559 := join (a:=0) (n:=32) (m:=35) (z:=7477) (w:=(-1918)) p123551x0_1 p123551x1_3
private theorem r123551 : Mixed 123551 123552 := rect_one (certify (K:=117) (blocks:=67) (s:=58) (t:=5559) (by decide +kernel) s123551x0_1 p123551x0_3 (by decide +kernel))
private theorem g123551 : Mixed 123552 123553 := from_sparse (skip_interval (n:=1) (w:=0x20) (by decide +kernel))
private theorem s123553x0_1 : Sum (candidate 123553) 1 117 58 := checked (by decide +kernel)
private theorem p123553x0_1 : Sum (page 123553) 0 32 7468 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123553x1_2 : Sum (page 123553) 32 32 (-5971) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123553x2_3 : Sum (page 123553) 64 3 4062 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123553x1_3 : Sum (page 123553) 32 35 (-1909) := join (a:=32) (n:=32) (m:=3) (z:=(-5971)) (w:=4062) p123553x1_2 p123553x2_3
private theorem p123553x0_3 : Sum (page 123553) 0 67 5559 := join (a:=0) (n:=32) (m:=35) (z:=7468) (w:=(-1909)) p123553x0_1 p123553x1_3
private theorem r123553 : Mixed 123553 123554 := rect_one (certify (K:=117) (blocks:=67) (s:=58) (t:=5559) (by decide +kernel) s123553x0_1 p123553x0_3 (by decide +kernel))
private theorem g123553 : Mixed 123554 123581 := from_sparse (skip_interval (n:=27) (w:=0x1036025f8203202018100e020e8400602028101602048213a02038100602) (by decide +kernel))
private theorem s123581x0_1 : Sum (candidate 123581) 1 117 97 := checked (by decide +kernel)
private theorem p123581x0_1 : Sum (page 123581) 0 32 7478 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123581x1_2 : Sum (page 123581) 32 32 (-6012) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123581x2_3 : Sum (page 123581) 64 3 4054 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123581x1_3 : Sum (page 123581) 32 35 (-1958) := join (a:=32) (n:=32) (m:=3) (z:=(-6012)) (w:=4054) p123581x1_2 p123581x2_3
private theorem p123581x0_3 : Sum (page 123581) 0 67 5520 := join (a:=0) (n:=32) (m:=35) (z:=7478) (w:=(-1958)) p123581x0_1 p123581x1_3
private theorem r123581 : Mixed 123581 123582 := rect_one (certify (K:=117) (blocks:=67) (s:=97) (t:=5520) (by decide +kernel) s123581x0_1 p123581x0_3 (by decide +kernel))
private theorem g123581 : Mixed 123582 123583 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s123583x0_1 : Sum (candidate 123583) 1 117 95 := checked (by decide +kernel)
private theorem p123583x0_1 : Sum (page 123583) 0 32 7486 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123583x1_2 : Sum (page 123583) 32 32 (-6017) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123583x2_3 : Sum (page 123583) 64 3 4053 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123583x1_3 : Sum (page 123583) 32 35 (-1964) := join (a:=32) (n:=32) (m:=3) (z:=(-6017)) (w:=4053) p123583x1_2 p123583x2_3
private theorem p123583x0_3 : Sum (page 123583) 0 67 5522 := join (a:=0) (n:=32) (m:=35) (z:=7486) (w:=(-1964)) p123583x0_1 p123583x1_3
private theorem r123583 : Mixed 123583 123584 := rect_one (certify (K:=117) (blocks:=67) (s:=95) (t:=5522) (by decide +kernel) s123583x0_1 p123583x0_3 (by decide +kernel))
private theorem g123583 : Mixed 123584 123593 := from_sparse (skip_interval (n:=9) (w:=0x8018089204298080640) (by decide +kernel))
private theorem s123593x0_1 : Sum (candidate 123593) 1 117 82 := checked (by decide +kernel)
private theorem p123593x0_1 : Sum (page 123593) 0 32 7503 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123593x1_2 : Sum (page 123593) 32 32 (-6016) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123593x2_3 : Sum (page 123593) 64 3 4048 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123593x1_3 : Sum (page 123593) 32 35 (-1968) := join (a:=32) (n:=32) (m:=3) (z:=(-6016)) (w:=4048) p123593x1_2 p123593x2_3
private theorem p123593x0_3 : Sum (page 123593) 0 67 5535 := join (a:=0) (n:=32) (m:=35) (z:=7503) (w:=(-1968)) p123593x0_1 p123593x1_3
private theorem r123593 : Mixed 123593 123594 := rect_one (certify (K:=117) (blocks:=67) (s:=82) (t:=5535) (by decide +kernel) s123593x0_1 p123593x0_3 (by decide +kernel))
private theorem g123593 : Mixed 123594 123601 := from_sparse (skip_interval (n:=7) (w:=0x400e02048100a02) (by decide +kernel))
private theorem s123601x0_1 : Sum (candidate 123601) 1 117 91 := checked (by decide +kernel)
private theorem p123601x0_1 : Sum (page 123601) 0 32 7486 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123601x1_2 : Sum (page 123601) 32 32 (-6007) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123601x2_3 : Sum (page 123601) 64 3 4047 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123601x1_3 : Sum (page 123601) 32 35 (-1960) := join (a:=32) (n:=32) (m:=3) (z:=(-6007)) (w:=4047) p123601x1_2 p123601x2_3
private theorem p123601x0_3 : Sum (page 123601) 0 67 5526 := join (a:=0) (n:=32) (m:=35) (z:=7486) (w:=(-1960)) p123601x0_1 p123601x1_3
private theorem r123601 : Mixed 123601 123602 := rect_one (certify (K:=117) (blocks:=67) (s:=91) (t:=5526) (by decide +kernel) s123601x0_1 p123601x0_3 (by decide +kernel))
private theorem g123601 : Mixed 123602 123619 := from_sparse (skip_interval (n:=17) (w:=0x2068801202038108e02018201602028100602) (by decide +kernel))
private theorem s123619x0_1 : Sum (candidate 123619) 1 117 122 := checked (by decide +kernel)
private theorem p123619x0_1 : Sum (page 123619) 0 32 7472 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123619x1_2 : Sum (page 123619) 32 32 (-6029) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123619x2_3 : Sum (page 123619) 64 3 4052 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123619x1_3 : Sum (page 123619) 32 35 (-1977) := join (a:=32) (n:=32) (m:=3) (z:=(-6029)) (w:=4052) p123619x1_2 p123619x2_3
private theorem p123619x0_3 : Sum (page 123619) 0 67 5495 := join (a:=0) (n:=32) (m:=35) (z:=7472) (w:=(-1977)) p123619x0_1 p123619x1_3
private theorem r123619 : Mixed 123619 123620 := rect_one (certify (K:=117) (blocks:=67) (s:=122) (t:=5495) (by decide +kernel) s123619x0_1 p123619x0_3 (by decide +kernel))
private theorem g123619 : Mixed 123620 123631 := from_sparse (skip_interval (n:=11) (w:=0x8160401808fa085a8080604) (by decide +kernel))
private theorem s123631x0_1 : Sum (candidate 123631) 1 117 117 := checked (by decide +kernel)
private theorem p123631x0_1 : Sum (page 123631) 0 32 7457 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123631x1_2 : Sum (page 123631) 32 32 (-6008) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123631x2_3 : Sum (page 123631) 64 3 4051 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123631x1_3 : Sum (page 123631) 32 35 (-1957) := join (a:=32) (n:=32) (m:=3) (z:=(-6008)) (w:=4051) p123631x1_2 p123631x2_3
private theorem p123631x0_3 : Sum (page 123631) 0 67 5500 := join (a:=0) (n:=32) (m:=35) (z:=7457) (w:=(-1957)) p123631x0_1 p123631x1_3
private theorem r123631 : Mixed 123631 123632 := rect_one (certify (K:=117) (blocks:=67) (s:=117) (t:=5500) (by decide +kernel) s123631x0_1 p123631x0_3 (by decide +kernel))
private theorem g123631 : Mixed 123632 123637 := from_sparse (skip_interval (n:=5) (w:=0x4028083610) (by decide +kernel))
private theorem s123637x0_1 : Sum (candidate 123637) 1 117 120 := checked (by decide +kernel)
private theorem p123637x0_1 : Sum (page 123637) 0 32 7440 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123637x1_2 : Sum (page 123637) 32 32 (-5992) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123637x2_3 : Sum (page 123637) 64 3 4049 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123637x1_3 : Sum (page 123637) 32 35 (-1943) := join (a:=32) (n:=32) (m:=3) (z:=(-5992)) (w:=4049) p123637x1_2 p123637x2_3
private theorem p123637x0_3 : Sum (page 123637) 0 67 5497 := join (a:=0) (n:=32) (m:=35) (z:=7440) (w:=(-1943)) p123637x0_1 p123637x1_3
private theorem r123637 : Mixed 123637 123638 := rect_one (certify (K:=117) (blocks:=67) (s:=120) (t:=5497) (by decide +kernel) s123637x0_1 p123637x0_3 (by decide +kernel))
private theorem g123637 : Mixed 123638 123653 := from_sparse (skip_interval (n:=15) (w:=0x1012021ac007a02018101a02038200602) (by decide +kernel))
private theorem s123653x0_1 : Sum (candidate 123653) 1 117 101 := checked (by decide +kernel)
private theorem p123653x0_1 : Sum (page 123653) 0 32 7457 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123653x1_2 : Sum (page 123653) 32 32 (-5992) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123653x2_3 : Sum (page 123653) 64 3 4051 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123653x1_3 : Sum (page 123653) 32 35 (-1941) := join (a:=32) (n:=32) (m:=3) (z:=(-5992)) (w:=4051) p123653x1_2 p123653x2_3
private theorem p123653x0_3 : Sum (page 123653) 0 67 5516 := join (a:=0) (n:=32) (m:=35) (z:=7457) (w:=(-1941)) p123653x0_1 p123653x1_3
private theorem r123653 : Mixed 123653 123654 := rect_one (certify (K:=117) (blocks:=67) (s:=101) (t:=5516) (by decide +kernel) s123653x0_1 p123653x0_3 (by decide +kernel))
private theorem g123653 : Mixed 123654 123661 := from_sparse (skip_interval (n:=7) (w:=0x103e02018200a02) (by decide +kernel))
private theorem s123661x0_1 : Sum (candidate 123661) 1 117 130 := checked (by decide +kernel)
private theorem p123661x0_1 : Sum (page 123661) 0 32 7422 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123661x1_2 : Sum (page 123661) 32 32 (-5986) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123661x2_3 : Sum (page 123661) 64 3 4051 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123661x1_3 : Sum (page 123661) 32 35 (-1935) := join (a:=32) (n:=32) (m:=3) (z:=(-5986)) (w:=4051) p123661x1_2 p123661x2_3
private theorem p123661x0_3 : Sum (page 123661) 0 67 5487 := join (a:=0) (n:=32) (m:=35) (z:=7422) (w:=(-1935)) p123661x0_1 p123661x1_3
private theorem r123661 : Mixed 123661 123662 := rect_one (certify (K:=117) (blocks:=67) (s:=130) (t:=5487) (by decide +kernel) s123661x0_1 p123661x0_3 (by decide +kernel))
private theorem g123661 : Mixed 123662 123667 := from_sparse (skip_interval (n:=5) (w:=0x2028400602) (by decide +kernel))
private theorem s123667x0_1 : Sum (candidate 123667) 1 117 134 := checked (by decide +kernel)
private theorem p123667x0_1 : Sum (page 123667) 0 32 7392 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123667x1_2 : Sum (page 123667) 32 32 (-5958) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123667x2_3 : Sum (page 123667) 64 3 4049 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123667x1_3 : Sum (page 123667) 32 35 (-1909) := join (a:=32) (n:=32) (m:=3) (z:=(-5958)) (w:=4049) p123667x1_2 p123667x2_3
private theorem p123667x0_3 : Sum (page 123667) 0 67 5483 := join (a:=0) (n:=32) (m:=35) (z:=7392) (w:=(-1909)) p123667x0_1 p123667x1_3
private theorem r123667 : Mixed 123667 123668 := rect_one (certify (K:=117) (blocks:=67) (s:=134) (t:=5483) (by decide +kernel) s123667x0_1 p123667x0_3 (by decide +kernel))
private theorem g123667 : Mixed 123668 123677 := from_sparse (skip_interval (n:=9) (w:=0x4018081608098081204) (by decide +kernel))
private theorem s123677x0_1 : Sum (candidate 123677) 1 117 137 := checked (by decide +kernel)
private theorem p123677x0_1 : Sum (page 123677) 0 32 7408 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123677x1_2 : Sum (page 123677) 32 32 (-5969) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123677x2_3 : Sum (page 123677) 64 3 4041 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123677x1_3 : Sum (page 123677) 32 35 (-1928) := join (a:=32) (n:=32) (m:=3) (z:=(-5969)) (w:=4041) p123677x1_2 p123677x2_3
private theorem p123677x0_3 : Sum (page 123677) 0 67 5480 := join (a:=0) (n:=32) (m:=35) (z:=7408) (w:=(-1928)) p123677x0_1 p123677x1_3
private theorem r123677 : Mixed 123677 123678 := rect_one (certify (K:=117) (blocks:=67) (s:=137) (t:=5480) (by decide +kernel) s123677x0_1 p123677x0_3 (by decide +kernel))
private theorem g123677 : Mixed 123678 123701 := from_sparse (skip_interval (n:=23) (w:=0x100602038400a02018104a0259821e602028100e0201882a202) (by decide +kernel))
private theorem s123701x0_1 : Sum (candidate 123701) 1 117 152 := checked (by decide +kernel)
private theorem p123701x0_1 : Sum (page 123701) 0 32 7400 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123701x1_2 : Sum (page 123701) 32 32 (-5986) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123701x2_3 : Sum (page 123701) 64 3 4051 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123701x1_3 : Sum (page 123701) 32 35 (-1935) := join (a:=32) (n:=32) (m:=3) (z:=(-5986)) (w:=4051) p123701x1_2 p123701x2_3
private theorem p123701x0_3 : Sum (page 123701) 0 67 5465 := join (a:=0) (n:=32) (m:=35) (z:=7400) (w:=(-1935)) p123701x0_1 p123701x1_3
private theorem r123701 : Mixed 123701 123702 := rect_one (certify (K:=117) (blocks:=67) (s:=152) (t:=5465) (by decide +kernel) s123701x0_1 p123701x0_3 (by decide +kernel))
private theorem g123701 : Mixed 123702 123707 := from_sparse (skip_interval (n:=5) (w:=0x204820ce02) (by decide +kernel))
private theorem s123707x0_1 : Sum (candidate 123707) 1 117 165 := checked (by decide +kernel)
private theorem p123707x0_1 : Sum (page 123707) 0 32 7393 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123707x1_2 : Sum (page 123707) 32 32 (-6001) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123707x2_3 : Sum (page 123707) 64 3 4060 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123707x1_3 : Sum (page 123707) 32 35 (-1941) := join (a:=32) (n:=32) (m:=3) (z:=(-6001)) (w:=4060) p123707x1_2 p123707x2_3
private theorem p123707x0_3 : Sum (page 123707) 0 67 5452 := join (a:=0) (n:=32) (m:=35) (z:=7393) (w:=(-1941)) p123707x0_1 p123707x1_3
private theorem r123707 : Mixed 123707 123708 := rect_one (certify (K:=117) (blocks:=67) (s:=165) (t:=5452) (by decide +kernel) s123707x0_1 p123707x0_3 (by decide +kernel))
private theorem g123707 : Mixed 123708 123719 := from_sparse (skip_interval (n:=11) (w:=0x80604028098240018082204) (by decide +kernel))
private theorem s123719x0_1 : Sum (candidate 123719) 1 117 157 := checked (by decide +kernel)
private theorem p123719x0_1 : Sum (page 123719) 0 32 7402 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123719x1_2 : Sum (page 123719) 32 32 (-6001) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123719x2_3 : Sum (page 123719) 64 3 4059 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123719x1_3 : Sum (page 123719) 32 35 (-1942) := join (a:=32) (n:=32) (m:=3) (z:=(-6001)) (w:=4059) p123719x1_2 p123719x2_3
private theorem p123719x0_3 : Sum (page 123719) 0 67 5460 := join (a:=0) (n:=32) (m:=35) (z:=7402) (w:=(-1942)) p123719x0_1 p123719x1_3
private theorem r123719 : Mixed 123719 123720 := rect_one (certify (K:=117) (blocks:=67) (s:=157) (t:=5460) (by decide +kernel) s123719x0_1 p123719x0_3 (by decide +kernel))
private theorem g123719 : Mixed 123720 123727 := from_sparse (skip_interval (n:=7) (w:=0x83204048081a08) (by decide +kernel))
private theorem s123727x0_1 : Sum (candidate 123727) 1 117 152 := checked (by decide +kernel)
private theorem p123727x0_1 : Sum (page 123727) 0 32 7390 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123727x1_2 : Sum (page 123727) 32 32 (-5982) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123727x2_3 : Sum (page 123727) 64 3 4057 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123727x1_3 : Sum (page 123727) 32 35 (-1925) := join (a:=32) (n:=32) (m:=3) (z:=(-5982)) (w:=4057) p123727x1_2 p123727x2_3
private theorem p123727x0_3 : Sum (page 123727) 0 67 5465 := join (a:=0) (n:=32) (m:=35) (z:=7390) (w:=(-1925)) p123727x0_1 p123727x1_3
private theorem r123727 : Mixed 123727 123728 := rect_one (certify (K:=117) (blocks:=67) (s:=152) (t:=5465) (by decide +kernel) s123727x0_1 p123727x0_3 (by decide +kernel))
private theorem g123727 : Mixed 123728 123731 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s123731x0_1 : Sum (candidate 123731) 1 117 140 := checked (by decide +kernel)
private theorem p123731x0_1 : Sum (page 123731) 0 32 7399 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123731x1_2 : Sum (page 123731) 32 32 (-5976) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123731x2_3 : Sum (page 123731) 64 3 4054 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123731x1_3 : Sum (page 123731) 32 35 (-1922) := join (a:=32) (n:=32) (m:=3) (z:=(-5976)) (w:=4054) p123731x1_2 p123731x2_3
private theorem p123731x0_3 : Sum (page 123731) 0 67 5477 := join (a:=0) (n:=32) (m:=35) (z:=7399) (w:=(-1922)) p123731x0_1 p123731x1_3
private theorem r123731 : Mixed 123731 123732 := rect_one (certify (K:=117) (blocks:=67) (s:=140) (t:=5477) (by decide +kernel) s123731x0_1 p123731x0_3 (by decide +kernel))
private theorem g123731 : Mixed 123732 123733 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s123733x0_1 : Sum (candidate 123733) 1 117 141 := checked (by decide +kernel)
private theorem p123733x0_1 : Sum (page 123733) 0 32 7399 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123733x1_2 : Sum (page 123733) 32 32 (-5977) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123733x2_3 : Sum (page 123733) 64 3 4054 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123733x1_3 : Sum (page 123733) 32 35 (-1923) := join (a:=32) (n:=32) (m:=3) (z:=(-5977)) (w:=4054) p123733x1_2 p123733x2_3
private theorem p123733x0_3 : Sum (page 123733) 0 67 5476 := join (a:=0) (n:=32) (m:=35) (z:=7399) (w:=(-1923)) p123733x0_1 p123733x1_3
private theorem r123733 : Mixed 123733 123734 := rect_one (certify (K:=117) (blocks:=67) (s:=141) (t:=5476) (by decide +kernel) s123733x0_1 p123733x0_3 (by decide +kernel))
private theorem g123733 : Mixed 123734 123737 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s123737x0_1 : Sum (candidate 123737) 1 117 131 := checked (by decide +kernel)
private theorem p123737x0_1 : Sum (page 123737) 0 32 7389 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123737x1_2 : Sum (page 123737) 32 32 (-5959) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123737x2_3 : Sum (page 123737) 64 3 4056 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123737x1_3 : Sum (page 123737) 32 35 (-1903) := join (a:=32) (n:=32) (m:=3) (z:=(-5959)) (w:=4056) p123737x1_2 p123737x2_3
private theorem p123737x0_3 : Sum (page 123737) 0 67 5486 := join (a:=0) (n:=32) (m:=35) (z:=7389) (w:=(-1903)) p123737x0_1 p123737x1_3
private theorem r123737 : Mixed 123737 123738 := rect_one (certify (K:=117) (blocks:=67) (s:=131) (t:=5486) (by decide +kernel) s123737x0_1 p123737x0_3 (by decide +kernel))
private theorem g123737 : Mixed 123738 123757 := from_sparse (skip_interval (n:=19) (w:=0x100a02018205e022181006020288022020d8100e02) (by decide +kernel))
private theorem s123757x0_1 : Sum (candidate 123757) 1 117 149 := checked (by decide +kernel)
private theorem p123757x0_1 : Sum (page 123757) 0 32 7410 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123757x1_2 : Sum (page 123757) 32 32 (-6010) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123757x2_3 : Sum (page 123757) 64 3 4068 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123757x1_3 : Sum (page 123757) 32 35 (-1942) := join (a:=32) (n:=32) (m:=3) (z:=(-6010)) (w:=4068) p123757x1_2 p123757x2_3
private theorem p123757x0_3 : Sum (page 123757) 0 67 5468 := join (a:=0) (n:=32) (m:=35) (z:=7410) (w:=(-1942)) p123757x0_1 p123757x1_3
private theorem r123757 : Mixed 123757 123758 := rect_one (certify (K:=117) (blocks:=67) (s:=149) (t:=5468) (by decide +kernel) s123757x0_1 p123757x0_3 (by decide +kernel))
private theorem g123757 : Mixed 123758 123787 := from_sparse (skip_interval (n:=29) (w:=0x202820060203810520204a0032020681006021e8200e02018102e02058401202) (by decide +kernel))
private theorem s123787x0_1 : Sum (candidate 123787) 1 117 137 := checked (by decide +kernel)
private theorem p123787x0_1 : Sum (page 123787) 0 32 7405 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123787x1_2 : Sum (page 123787) 32 32 (-5981) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123787x2_3 : Sum (page 123787) 64 3 4056 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123787x1_3 : Sum (page 123787) 32 35 (-1925) := join (a:=32) (n:=32) (m:=3) (z:=(-5981)) (w:=4056) p123787x1_2 p123787x2_3
private theorem p123787x0_3 : Sum (page 123787) 0 67 5480 := join (a:=0) (n:=32) (m:=35) (z:=7405) (w:=(-1925)) p123787x0_1 p123787x1_3
private theorem r123787 : Mixed 123787 123788 := rect_one (certify (K:=117) (blocks:=67) (s:=137) (t:=5480) (by decide +kernel) s123787x0_1 p123787x0_3 (by decide +kernel))
private theorem g123787 : Mixed 123788 123791 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s123791x0_1 : Sum (candidate 123791) 1 117 139 := checked (by decide +kernel)
private theorem p123791x0_1 : Sum (page 123791) 0 32 7405 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123791x1_2 : Sum (page 123791) 32 32 (-5984) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123791x2_3 : Sum (page 123791) 64 3 4057 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123791x1_3 : Sum (page 123791) 32 35 (-1927) := join (a:=32) (n:=32) (m:=3) (z:=(-5984)) (w:=4057) p123791x1_2 p123791x2_3
private theorem p123791x0_3 : Sum (page 123791) 0 67 5478 := join (a:=0) (n:=32) (m:=35) (z:=7405) (w:=(-1927)) p123791x0_1 p123791x1_3
private theorem r123791 : Mixed 123791 123792 := rect_one (certify (K:=117) (blocks:=67) (s:=139) (t:=5478) (by decide +kernel) s123791x0_1 p123791x0_3 (by decide +kernel))
private theorem g123791 : Mixed 123792 123803 := from_sparse (skip_interval (n:=11) (w:=0x806080680856040d8089e10) (by decide +kernel))
private theorem s123803x0_1 : Sum (candidate 123803) 1 117 126 := checked (by decide +kernel)
private theorem p123803x0_1 : Sum (page 123803) 0 32 7396 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123803x1_2 : Sum (page 123803) 32 32 (-5957) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123803x2_3 : Sum (page 123803) 64 3 4052 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123803x1_3 : Sum (page 123803) 32 35 (-1905) := join (a:=32) (n:=32) (m:=3) (z:=(-5957)) (w:=4052) p123803x1_2 p123803x2_3
private theorem p123803x0_3 : Sum (page 123803) 0 67 5491 := join (a:=0) (n:=32) (m:=35) (z:=7396) (w:=(-1905)) p123803x0_1 p123803x1_3
private theorem r123803 : Mixed 123803 123804 := rect_one (certify (K:=117) (blocks:=67) (s:=126) (t:=5491) (by decide +kernel) s123803x0_1 p123803x0_3 (by decide +kernel))
private theorem g123803 : Mixed 123804 123817 := from_sparse (skip_interval (n:=13) (w:=0x8028081204088080e20018080a04) (by decide +kernel))
private theorem s123817x0_1 : Sum (candidate 123817) 1 117 125 := checked (by decide +kernel)
private theorem p123817x0_1 : Sum (page 123817) 0 32 7407 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123817x1_2 : Sum (page 123817) 32 32 (-5966) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123817x2_3 : Sum (page 123817) 64 3 4051 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123817x1_3 : Sum (page 123817) 32 35 (-1915) := join (a:=32) (n:=32) (m:=3) (z:=(-5966)) (w:=4051) p123817x1_2 p123817x2_3
private theorem p123817x0_3 : Sum (page 123817) 0 67 5492 := join (a:=0) (n:=32) (m:=35) (z:=7407) (w:=(-1915)) p123817x0_1 p123817x1_3
private theorem r123817 : Mixed 123817 123818 := rect_one (certify (K:=117) (blocks:=67) (s:=125) (t:=5492) (by decide +kernel) s123817x0_1 p123817x0_3 (by decide +kernel))
private theorem g123817 : Mixed 123818 123821 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s123821x0_1 : Sum (candidate 123821) 1 117 122 := checked (by decide +kernel)
private theorem p123821x0_1 : Sum (page 123821) 0 32 7397 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123821x1_2 : Sum (page 123821) 32 32 (-5957) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123821x2_3 : Sum (page 123821) 64 3 4055 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123821x1_3 : Sum (page 123821) 32 35 (-1902) := join (a:=32) (n:=32) (m:=3) (z:=(-5957)) (w:=4055) p123821x1_2 p123821x2_3
private theorem p123821x0_3 : Sum (page 123821) 0 67 5495 := join (a:=0) (n:=32) (m:=35) (z:=7397) (w:=(-1902)) p123821x0_1 p123821x1_3
private theorem r123821 : Mixed 123821 123822 := rect_one (certify (K:=117) (blocks:=67) (s:=122) (t:=5495) (by decide +kernel) s123821x0_1 p123821x0_3 (by decide +kernel))
private theorem g123821 : Mixed 123822 123829 := from_sparse (skip_interval (n:=7) (w:=0x10160201842ae02) (by decide +kernel))
private theorem s123829x0_1 : Sum (candidate 123829) 1 117 100 := checked (by decide +kernel)
private theorem p123829x0_1 : Sum (page 123829) 0 32 7409 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123829x1_2 : Sum (page 123829) 32 32 (-5951) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123829x2_3 : Sum (page 123829) 64 3 4059 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123829x1_3 : Sum (page 123829) 32 35 (-1892) := join (a:=32) (n:=32) (m:=3) (z:=(-5951)) (w:=4059) p123829x1_2 p123829x2_3
private theorem p123829x0_3 : Sum (page 123829) 0 67 5517 := join (a:=0) (n:=32) (m:=35) (z:=7409) (w:=(-1892)) p123829x0_1 p123829x1_3
private theorem r123829 : Mixed 123829 123830 := rect_one (certify (K:=117) (blocks:=67) (s:=100) (t:=5517) (by decide +kernel) s123829x0_1 p123829x0_3 (by decide +kernel))
private theorem g123829 : Mixed 123830 123833 := from_sparse (skip_interval (n:=3) (w:=0x201202) (by decide +kernel))
private theorem s123833x0_1 : Sum (candidate 123833) 1 117 77 := checked (by decide +kernel)
private theorem p123833x0_1 : Sum (page 123833) 0 32 7416 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123833x1_2 : Sum (page 123833) 32 32 (-5935) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123833x2_3 : Sum (page 123833) 64 3 4059 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123833x1_3 : Sum (page 123833) 32 35 (-1876) := join (a:=32) (n:=32) (m:=3) (z:=(-5935)) (w:=4059) p123833x1_2 p123833x2_3
private theorem p123833x0_3 : Sum (page 123833) 0 67 5540 := join (a:=0) (n:=32) (m:=35) (z:=7416) (w:=(-1876)) p123833x0_1 p123833x1_3
private theorem r123833 : Mixed 123833 123834 := rect_one (certify (K:=117) (blocks:=67) (s:=77) (t:=5540) (by decide +kernel) s123833x0_1 p123833x0_3 (by decide +kernel))
private theorem g123833 : Mixed 123834 123853 := from_sparse (skip_interval (n:=19) (w:=0x100e02288221e020281006021d9004a02018100a02) (by decide +kernel))
private theorem s123853x0_1 : Sum (candidate 123853) 1 117 67 := checked (by decide +kernel)
private theorem p123853x0_1 : Sum (page 123853) 0 32 7447 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123853x1_2 : Sum (page 123853) 32 32 (-5952) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123853x2_3 : Sum (page 123853) 64 3 4055 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123853x1_3 : Sum (page 123853) 32 35 (-1897) := join (a:=32) (n:=32) (m:=3) (z:=(-5952)) (w:=4055) p123853x1_2 p123853x2_3
private theorem p123853x0_3 : Sum (page 123853) 0 67 5550 := join (a:=0) (n:=32) (m:=35) (z:=7447) (w:=(-1897)) p123853x0_1 p123853x1_3
private theorem r123853 : Mixed 123853 123854 := rect_one (certify (K:=117) (blocks:=67) (s:=67) (t:=5550) (by decide +kernel) s123853x0_1 p123853x0_3 (by decide +kernel))
private theorem g123853 : Mixed 123854 123863 := from_sparse (skip_interval (n:=9) (w:=0x2018103a02698400602) (by decide +kernel))
private theorem s123863x0_1 : Sum (candidate 123863) 1 117 59 := checked (by decide +kernel)
private theorem p123863x0_1 : Sum (page 123863) 0 32 7473 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123863x1_2 : Sum (page 123863) 32 32 (-5966) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123863x2_3 : Sum (page 123863) 64 3 4051 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123863x1_3 : Sum (page 123863) 32 35 (-1915) := join (a:=32) (n:=32) (m:=3) (z:=(-5966)) (w:=4051) p123863x1_2 p123863x2_3
private theorem p123863x0_3 : Sum (page 123863) 0 67 5558 := join (a:=0) (n:=32) (m:=35) (z:=7473) (w:=(-1915)) p123863x0_1 p123863x1_3
private theorem r123863 : Mixed 123863 123864 := rect_one (certify (K:=117) (blocks:=67) (s:=59) (t:=5558) (by decide +kernel) s123863x0_1 p123863x0_3 (by decide +kernel))
private theorem g123863 : Mixed 123864 123887 := from_sparse (skip_interval (n:=23) (w:=0x812042180892080180952043e808062005808c204048080a08) (by decide +kernel))
private theorem s123887x0_1 : Sum (candidate 123887) 1 117 93 := checked (by decide +kernel)
private theorem p123887x0_1 : Sum (page 123887) 0 32 7443 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123887x1_2 : Sum (page 123887) 32 32 (-5975) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123887x2_3 : Sum (page 123887) 64 3 4056 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123887x1_3 : Sum (page 123887) 32 35 (-1919) := join (a:=32) (n:=32) (m:=3) (z:=(-5975)) (w:=4056) p123887x1_2 p123887x2_3
private theorem p123887x0_3 : Sum (page 123887) 0 67 5524 := join (a:=0) (n:=32) (m:=35) (z:=7443) (w:=(-1919)) p123887x0_1 p123887x1_3
private theorem r123887 : Mixed 123887 123888 := rect_one (certify (K:=117) (blocks:=67) (s:=93) (t:=5524) (by decide +kernel) s123887x0_1 p123887x0_3 (by decide +kernel))
private theorem g123887 : Mixed 123888 123911 := from_sparse (skip_interval (n:=23) (w:=0x80604038080a790d8082e04098080608028080e0401809ca10) (by decide +kernel))
private theorem s123911x0_1 : Sum (candidate 123911) 1 117 108 := checked (by decide +kernel)
private theorem p123911x0_1 : Sum (page 123911) 0 32 7414 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123911x1_2 : Sum (page 123911) 32 32 (-5962) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123911x2_3 : Sum (page 123911) 64 3 4057 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123911x1_3 : Sum (page 123911) 32 35 (-1905) := join (a:=32) (n:=32) (m:=3) (z:=(-5962)) (w:=4057) p123911x1_2 p123911x2_3
private theorem p123911x0_3 : Sum (page 123911) 0 67 5509 := join (a:=0) (n:=32) (m:=35) (z:=7414) (w:=(-1905)) p123911x0_1 p123911x1_3
private theorem r123911 : Mixed 123911 123912 := rect_one (certify (K:=117) (blocks:=67) (s:=108) (t:=5509) (by decide +kernel) s123911x0_1 p123911x0_3 (by decide +kernel))
private theorem g123911 : Mixed 123912 123923 := from_sparse (skip_interval (n:=11) (w:=0x81210298083a04018082208) (by decide +kernel))
private theorem s123923x0_1 : Sum (candidate 123923) 1 117 116 := checked (by decide +kernel)
private theorem p123923x0_1 : Sum (page 123923) 0 32 7413 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123923x1_2 : Sum (page 123923) 32 32 (-5966) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123923x2_3 : Sum (page 123923) 64 3 4054 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123923x1_3 : Sum (page 123923) 32 35 (-1912) := join (a:=32) (n:=32) (m:=3) (z:=(-5966)) (w:=4054) p123923x1_2 p123923x2_3
private theorem p123923x0_3 : Sum (page 123923) 0 67 5501 := join (a:=0) (n:=32) (m:=35) (z:=7413) (w:=(-1912)) p123923x0_1 p123923x1_3
private theorem r123923 : Mixed 123923 123924 := rect_one (certify (K:=117) (blocks:=67) (s:=116) (t:=5501) (by decide +kernel) s123923x0_1 p123923x0_3 (by decide +kernel))
private theorem g123923 : Mixed 123924 123931 := from_sparse (skip_interval (n:=7) (w:=0x81a08018083204) (by decide +kernel))
private theorem s123931x0_1 : Sum (candidate 123931) 1 117 129 := checked (by decide +kernel)
private theorem p123931x0_1 : Sum (page 123931) 0 32 7443 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123931x1_2 : Sum (page 123931) 32 32 (-6006) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123931x2_3 : Sum (page 123931) 64 3 4051 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123931x1_3 : Sum (page 123931) 32 35 (-1955) := join (a:=32) (n:=32) (m:=3) (z:=(-6006)) (w:=4051) p123931x1_2 p123931x2_3
private theorem p123931x0_3 : Sum (page 123931) 0 67 5488 := join (a:=0) (n:=32) (m:=35) (z:=7443) (w:=(-1955)) p123931x0_1 p123931x1_3
private theorem r123931 : Mixed 123931 123932 := rect_one (certify (K:=117) (blocks:=67) (s:=129) (t:=5488) (by decide +kernel) s123931x0_1 p123931x0_3 (by decide +kernel))
private theorem g123931 : Mixed 123932 123941 := from_sparse (skip_interval (n:=9) (w:=0x4048081620028080604) (by decide +kernel))
private theorem s123941x0_1 : Sum (candidate 123941) 1 117 114 := checked (by decide +kernel)
private theorem p123941x0_1 : Sum (page 123941) 0 32 7470 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123941x1_2 : Sum (page 123941) 32 32 (-6017) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123941x2_3 : Sum (page 123941) 64 3 4050 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p123941x1_3 : Sum (page 123941) 32 35 (-1967) := join (a:=32) (n:=32) (m:=3) (z:=(-6017)) (w:=4050) p123941x1_2 p123941x2_3
private theorem p123941x0_3 : Sum (page 123941) 0 67 5503 := join (a:=0) (n:=32) (m:=35) (z:=7470) (w:=(-1967)) p123941x0_1 p123941x1_3
private theorem r123941 : Mixed 123941 123942 := rect_one (certify (K:=117) (blocks:=67) (s:=114) (t:=5503) (by decide +kernel) s123941x0_1 p123941x0_3 (by decide +kernel))
private theorem g123941 : Mixed 123942 123953 := from_sparse (skip_interval (n:=11) (w:=0x400602038102202018205202) (by decide +kernel))
private theorem h0_1 : Mixed 123427 123428 := r123427
private theorem h1_2 : Mixed 123428 123433 := g123427
private theorem h2_3 : Mixed 123433 123434 := r123433
private theorem h1_3 : Mixed 123428 123434 := mixed_join (b:=123433) h1_2 h2_3
private theorem h0_3 : Mixed 123427 123434 := mixed_join (b:=123428) h0_1 h1_3
private theorem h3_4 : Mixed 123434 123439 := g123433
private theorem h4_5 : Mixed 123439 123440 := r123439
private theorem h5_6 : Mixed 123440 123449 := g123439
private theorem h4_6 : Mixed 123439 123449 := mixed_join (b:=123440) h4_5 h5_6
private theorem h3_6 : Mixed 123434 123449 := mixed_join (b:=123439) h3_4 h4_6
private theorem h0_6 : Mixed 123427 123449 := mixed_join (b:=123434) h0_3 h3_6
private theorem h6_7 : Mixed 123449 123450 := r123449
private theorem h7_8 : Mixed 123450 123457 := g123449
private theorem h8_9 : Mixed 123457 123458 := r123457
private theorem h7_9 : Mixed 123450 123458 := mixed_join (b:=123457) h7_8 h8_9
private theorem h6_9 : Mixed 123449 123458 := mixed_join (b:=123450) h6_7 h7_9
private theorem h9_10 : Mixed 123458 123479 := g123457
private theorem h10_11 : Mixed 123479 123480 := r123479
private theorem h11_12 : Mixed 123480 123491 := g123479
private theorem h10_12 : Mixed 123479 123491 := mixed_join (b:=123480) h10_11 h11_12
private theorem h9_12 : Mixed 123458 123491 := mixed_join (b:=123479) h9_10 h10_12
private theorem h6_12 : Mixed 123449 123491 := mixed_join (b:=123458) h6_9 h9_12
private theorem h0_12 : Mixed 123427 123491 := mixed_join (b:=123449) h0_6 h6_12
private theorem h12_13 : Mixed 123491 123492 := r123491
private theorem h13_14 : Mixed 123492 123493 := g123491
private theorem h14_15 : Mixed 123493 123494 := r123493
private theorem h13_15 : Mixed 123492 123494 := mixed_join (b:=123493) h13_14 h14_15
private theorem h12_15 : Mixed 123491 123494 := mixed_join (b:=123492) h12_13 h13_15
private theorem h15_16 : Mixed 123494 123499 := g123493
private theorem h16_17 : Mixed 123499 123500 := r123499
private theorem h17_18 : Mixed 123500 123503 := g123499
private theorem h16_18 : Mixed 123499 123503 := mixed_join (b:=123500) h16_17 h17_18
private theorem h15_18 : Mixed 123494 123503 := mixed_join (b:=123499) h15_16 h16_18
private theorem h12_18 : Mixed 123491 123503 := mixed_join (b:=123494) h12_15 h15_18
private theorem h18_19 : Mixed 123503 123504 := r123503
private theorem h19_20 : Mixed 123504 123517 := g123503
private theorem h20_21 : Mixed 123517 123518 := r123517
private theorem h19_21 : Mixed 123504 123518 := mixed_join (b:=123517) h19_20 h20_21
private theorem h18_21 : Mixed 123503 123518 := mixed_join (b:=123504) h18_19 h19_21
private theorem h21_22 : Mixed 123518 123527 := g123517
private theorem h22_23 : Mixed 123527 123528 := r123527
private theorem h23_24 : Mixed 123528 123547 := g123527
private theorem h22_24 : Mixed 123527 123547 := mixed_join (b:=123528) h22_23 h23_24
private theorem h21_24 : Mixed 123518 123547 := mixed_join (b:=123527) h21_22 h22_24
private theorem h18_24 : Mixed 123503 123547 := mixed_join (b:=123518) h18_21 h21_24
private theorem h12_24 : Mixed 123491 123547 := mixed_join (b:=123503) h12_18 h18_24
private theorem h0_24 : Mixed 123427 123547 := mixed_join (b:=123491) h0_12 h12_24
private theorem h24_25 : Mixed 123547 123548 := r123547
private theorem h25_26 : Mixed 123548 123551 := g123547
private theorem h26_27 : Mixed 123551 123552 := r123551
private theorem h25_27 : Mixed 123548 123552 := mixed_join (b:=123551) h25_26 h26_27
private theorem h24_27 : Mixed 123547 123552 := mixed_join (b:=123548) h24_25 h25_27
private theorem h27_28 : Mixed 123552 123553 := g123551
private theorem h28_29 : Mixed 123553 123554 := r123553
private theorem h29_30 : Mixed 123554 123581 := g123553
private theorem h28_30 : Mixed 123553 123581 := mixed_join (b:=123554) h28_29 h29_30
private theorem h27_30 : Mixed 123552 123581 := mixed_join (b:=123553) h27_28 h28_30
private theorem h24_30 : Mixed 123547 123581 := mixed_join (b:=123552) h24_27 h27_30
private theorem h30_31 : Mixed 123581 123582 := r123581
private theorem h31_32 : Mixed 123582 123583 := g123581
private theorem h32_33 : Mixed 123583 123584 := r123583
private theorem h31_33 : Mixed 123582 123584 := mixed_join (b:=123583) h31_32 h32_33
private theorem h30_33 : Mixed 123581 123584 := mixed_join (b:=123582) h30_31 h31_33
private theorem h33_34 : Mixed 123584 123593 := g123583
private theorem h34_35 : Mixed 123593 123594 := r123593
private theorem h35_36 : Mixed 123594 123601 := g123593
private theorem h34_36 : Mixed 123593 123601 := mixed_join (b:=123594) h34_35 h35_36
private theorem h33_36 : Mixed 123584 123601 := mixed_join (b:=123593) h33_34 h34_36
private theorem h30_36 : Mixed 123581 123601 := mixed_join (b:=123584) h30_33 h33_36
private theorem h24_36 : Mixed 123547 123601 := mixed_join (b:=123581) h24_30 h30_36
private theorem h36_37 : Mixed 123601 123602 := r123601
private theorem h37_38 : Mixed 123602 123619 := g123601
private theorem h38_39 : Mixed 123619 123620 := r123619
private theorem h37_39 : Mixed 123602 123620 := mixed_join (b:=123619) h37_38 h38_39
private theorem h36_39 : Mixed 123601 123620 := mixed_join (b:=123602) h36_37 h37_39
private theorem h39_40 : Mixed 123620 123631 := g123619
private theorem h40_41 : Mixed 123631 123632 := r123631
private theorem h41_42 : Mixed 123632 123637 := g123631
private theorem h40_42 : Mixed 123631 123637 := mixed_join (b:=123632) h40_41 h41_42
private theorem h39_42 : Mixed 123620 123637 := mixed_join (b:=123631) h39_40 h40_42
private theorem h36_42 : Mixed 123601 123637 := mixed_join (b:=123620) h36_39 h39_42
private theorem h42_43 : Mixed 123637 123638 := r123637
private theorem h43_44 : Mixed 123638 123653 := g123637
private theorem h44_45 : Mixed 123653 123654 := r123653
private theorem h43_45 : Mixed 123638 123654 := mixed_join (b:=123653) h43_44 h44_45
private theorem h42_45 : Mixed 123637 123654 := mixed_join (b:=123638) h42_43 h43_45
private theorem h45_46 : Mixed 123654 123661 := g123653
private theorem h46_47 : Mixed 123661 123662 := r123661
private theorem h47_48 : Mixed 123662 123667 := g123661
private theorem h46_48 : Mixed 123661 123667 := mixed_join (b:=123662) h46_47 h47_48
private theorem h45_48 : Mixed 123654 123667 := mixed_join (b:=123661) h45_46 h46_48
private theorem h42_48 : Mixed 123637 123667 := mixed_join (b:=123654) h42_45 h45_48
private theorem h36_48 : Mixed 123601 123667 := mixed_join (b:=123637) h36_42 h42_48
private theorem h24_48 : Mixed 123547 123667 := mixed_join (b:=123601) h24_36 h36_48
private theorem h0_48 : Mixed 123427 123667 := mixed_join (b:=123547) h0_24 h24_48
private theorem h48_49 : Mixed 123667 123668 := r123667
private theorem h49_50 : Mixed 123668 123677 := g123667
private theorem h50_51 : Mixed 123677 123678 := r123677
private theorem h49_51 : Mixed 123668 123678 := mixed_join (b:=123677) h49_50 h50_51
private theorem h48_51 : Mixed 123667 123678 := mixed_join (b:=123668) h48_49 h49_51
private theorem h51_52 : Mixed 123678 123701 := g123677
private theorem h52_53 : Mixed 123701 123702 := r123701
private theorem h53_54 : Mixed 123702 123707 := g123701
private theorem h52_54 : Mixed 123701 123707 := mixed_join (b:=123702) h52_53 h53_54
private theorem h51_54 : Mixed 123678 123707 := mixed_join (b:=123701) h51_52 h52_54
private theorem h48_54 : Mixed 123667 123707 := mixed_join (b:=123678) h48_51 h51_54
private theorem h54_55 : Mixed 123707 123708 := r123707
private theorem h55_56 : Mixed 123708 123719 := g123707
private theorem h56_57 : Mixed 123719 123720 := r123719
private theorem h55_57 : Mixed 123708 123720 := mixed_join (b:=123719) h55_56 h56_57
private theorem h54_57 : Mixed 123707 123720 := mixed_join (b:=123708) h54_55 h55_57
private theorem h57_58 : Mixed 123720 123727 := g123719
private theorem h58_59 : Mixed 123727 123728 := r123727
private theorem h59_60 : Mixed 123728 123731 := g123727
private theorem h58_60 : Mixed 123727 123731 := mixed_join (b:=123728) h58_59 h59_60
private theorem h57_60 : Mixed 123720 123731 := mixed_join (b:=123727) h57_58 h58_60
private theorem h54_60 : Mixed 123707 123731 := mixed_join (b:=123720) h54_57 h57_60
private theorem h48_60 : Mixed 123667 123731 := mixed_join (b:=123707) h48_54 h54_60
private theorem h60_61 : Mixed 123731 123732 := r123731
private theorem h61_62 : Mixed 123732 123733 := g123731
private theorem h62_63 : Mixed 123733 123734 := r123733
private theorem h61_63 : Mixed 123732 123734 := mixed_join (b:=123733) h61_62 h62_63
private theorem h60_63 : Mixed 123731 123734 := mixed_join (b:=123732) h60_61 h61_63
private theorem h63_64 : Mixed 123734 123737 := g123733
private theorem h64_65 : Mixed 123737 123738 := r123737
private theorem h65_66 : Mixed 123738 123757 := g123737
private theorem h64_66 : Mixed 123737 123757 := mixed_join (b:=123738) h64_65 h65_66
private theorem h63_66 : Mixed 123734 123757 := mixed_join (b:=123737) h63_64 h64_66
private theorem h60_66 : Mixed 123731 123757 := mixed_join (b:=123734) h60_63 h63_66
private theorem h66_67 : Mixed 123757 123758 := r123757
private theorem h67_68 : Mixed 123758 123787 := g123757
private theorem h68_69 : Mixed 123787 123788 := r123787
private theorem h67_69 : Mixed 123758 123788 := mixed_join (b:=123787) h67_68 h68_69
private theorem h66_69 : Mixed 123757 123788 := mixed_join (b:=123758) h66_67 h67_69
private theorem h69_70 : Mixed 123788 123791 := g123787
private theorem h70_71 : Mixed 123791 123792 := r123791
private theorem h71_72 : Mixed 123792 123803 := g123791
private theorem h70_72 : Mixed 123791 123803 := mixed_join (b:=123792) h70_71 h71_72
private theorem h69_72 : Mixed 123788 123803 := mixed_join (b:=123791) h69_70 h70_72
private theorem h66_72 : Mixed 123757 123803 := mixed_join (b:=123788) h66_69 h69_72
private theorem h60_72 : Mixed 123731 123803 := mixed_join (b:=123757) h60_66 h66_72
private theorem h48_72 : Mixed 123667 123803 := mixed_join (b:=123731) h48_60 h60_72
private theorem h72_73 : Mixed 123803 123804 := r123803
private theorem h73_74 : Mixed 123804 123817 := g123803
private theorem h74_75 : Mixed 123817 123818 := r123817
private theorem h73_75 : Mixed 123804 123818 := mixed_join (b:=123817) h73_74 h74_75
private theorem h72_75 : Mixed 123803 123818 := mixed_join (b:=123804) h72_73 h73_75
private theorem h75_76 : Mixed 123818 123821 := g123817
private theorem h76_77 : Mixed 123821 123822 := r123821
private theorem h77_78 : Mixed 123822 123829 := g123821
private theorem h76_78 : Mixed 123821 123829 := mixed_join (b:=123822) h76_77 h77_78
private theorem h75_78 : Mixed 123818 123829 := mixed_join (b:=123821) h75_76 h76_78
private theorem h72_78 : Mixed 123803 123829 := mixed_join (b:=123818) h72_75 h75_78
private theorem h78_79 : Mixed 123829 123830 := r123829
private theorem h79_80 : Mixed 123830 123833 := g123829
private theorem h80_81 : Mixed 123833 123834 := r123833
private theorem h79_81 : Mixed 123830 123834 := mixed_join (b:=123833) h79_80 h80_81
private theorem h78_81 : Mixed 123829 123834 := mixed_join (b:=123830) h78_79 h79_81
private theorem h81_82 : Mixed 123834 123853 := g123833
private theorem h82_83 : Mixed 123853 123854 := r123853
private theorem h83_84 : Mixed 123854 123863 := g123853
private theorem h82_84 : Mixed 123853 123863 := mixed_join (b:=123854) h82_83 h83_84
private theorem h81_84 : Mixed 123834 123863 := mixed_join (b:=123853) h81_82 h82_84
private theorem h78_84 : Mixed 123829 123863 := mixed_join (b:=123834) h78_81 h81_84
private theorem h72_84 : Mixed 123803 123863 := mixed_join (b:=123829) h72_78 h78_84
private theorem h84_85 : Mixed 123863 123864 := r123863
private theorem h85_86 : Mixed 123864 123887 := g123863
private theorem h86_87 : Mixed 123887 123888 := r123887
private theorem h85_87 : Mixed 123864 123888 := mixed_join (b:=123887) h85_86 h86_87
private theorem h84_87 : Mixed 123863 123888 := mixed_join (b:=123864) h84_85 h85_87
private theorem h87_88 : Mixed 123888 123911 := g123887
private theorem h88_89 : Mixed 123911 123912 := r123911
private theorem h89_90 : Mixed 123912 123923 := g123911
private theorem h88_90 : Mixed 123911 123923 := mixed_join (b:=123912) h88_89 h89_90
private theorem h87_90 : Mixed 123888 123923 := mixed_join (b:=123911) h87_88 h88_90
private theorem h84_90 : Mixed 123863 123923 := mixed_join (b:=123888) h84_87 h87_90
private theorem h90_91 : Mixed 123923 123924 := r123923
private theorem h91_92 : Mixed 123924 123931 := g123923
private theorem h92_93 : Mixed 123931 123932 := r123931
private theorem h91_93 : Mixed 123924 123932 := mixed_join (b:=123931) h91_92 h92_93
private theorem h90_93 : Mixed 123923 123932 := mixed_join (b:=123924) h90_91 h91_93
private theorem h93_94 : Mixed 123932 123941 := g123931
private theorem h94_95 : Mixed 123941 123942 := r123941
private theorem h95_96 : Mixed 123942 123953 := g123941
private theorem h94_96 : Mixed 123941 123953 := mixed_join (b:=123942) h94_95 h95_96
private theorem h93_96 : Mixed 123932 123953 := mixed_join (b:=123941) h93_94 h94_96
private theorem h90_96 : Mixed 123923 123953 := mixed_join (b:=123932) h90_93 h93_96
private theorem h84_96 : Mixed 123863 123953 := mixed_join (b:=123923) h84_90 h90_96
private theorem h72_96 : Mixed 123803 123953 := mixed_join (b:=123863) h72_84 h84_96
private theorem h48_96 : Mixed 123667 123953 := mixed_join (b:=123803) h48_72 h72_96
private theorem h0_96 : Mixed 123427 123953 := mixed_join (b:=123667) h0_48 h48_96
public theorem rows : Mixed 123427 123953 := h0_96
end ButheNumeric.Rect.RectGroup244
