module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup080
private theorem s35323x0_1 : Sum (candidate 35323) 1 192 (-428) := checked (by decide +kernel)
private theorem s35323x1_2 : Sum (candidate 35323) 193 29 (-1122) := checked (by decide +kernel)
private theorem s35323x0_2 : Sum (candidate 35323) 1 221 (-1550) := join (a:=1) (n:=192) (m:=29) (z:=(-428)) (w:=(-1122)) s35323x0_1 s35323x1_2
private theorem p35323x0_1 : Sum (page 35323) 0 32 26086 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35323x1_2 : Sum (page 35323) 32 32 (-20963) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35323x0_2 : Sum (page 35323) 0 64 5123 := join (a:=0) (n:=32) (m:=32) (z:=26086) (w:=(-20963)) p35323x0_1 p35323x1_2
private theorem p35323x2_3 : Sum (page 35323) 64 32 (-26808) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35323x3_4 : Sum (page 35323) 96 29 37159 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35323x2_4 : Sum (page 35323) 64 61 10351 := join (a:=64) (n:=32) (m:=29) (z:=(-26808)) (w:=37159) p35323x2_3 p35323x3_4
private theorem p35323x0_4 : Sum (page 35323) 0 125 15474 := join (a:=0) (n:=64) (m:=61) (z:=5123) (w:=10351) p35323x0_2 p35323x2_4
private theorem r35323 : Mixed 35323 35324 := rect_one (certify (K:=221) (blocks:=125) (s:=(-1550)) (t:=15474) (by decide +kernel) s35323x0_2 p35323x0_4 (by decide +kernel))
private theorem g35323 : Mixed 35324 35327 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s35327x0_1 : Sum (candidate 35327) 1 192 (-397) := checked (by decide +kernel)
private theorem s35327x1_2 : Sum (candidate 35327) 193 29 (-1107) := checked (by decide +kernel)
private theorem s35327x0_2 : Sum (candidate 35327) 1 221 (-1504) := join (a:=1) (n:=192) (m:=29) (z:=(-397)) (w:=(-1107)) s35327x0_1 s35327x1_2
private theorem p35327x0_1 : Sum (page 35327) 0 32 26044 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35327x1_2 : Sum (page 35327) 32 32 (-20926) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35327x0_2 : Sum (page 35327) 0 64 5118 := join (a:=0) (n:=32) (m:=32) (z:=26044) (w:=(-20926)) p35327x0_1 p35327x1_2
private theorem p35327x2_3 : Sum (page 35327) 64 32 (-26814) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35327x3_4 : Sum (page 35327) 96 29 37124 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35327x2_4 : Sum (page 35327) 64 61 10310 := join (a:=64) (n:=32) (m:=29) (z:=(-26814)) (w:=37124) p35327x2_3 p35327x3_4
private theorem p35327x0_4 : Sum (page 35327) 0 125 15428 := join (a:=0) (n:=64) (m:=61) (z:=5118) (w:=10310) p35327x0_2 p35327x2_4
private theorem r35327 : Mixed 35327 35328 := rect_one (certify (K:=221) (blocks:=125) (s:=(-1504)) (t:=15428) (by decide +kernel) s35327x0_2 p35327x0_4 (by decide +kernel))
private theorem g35327 : Mixed 35328 35339 := from_sparse (skip_interval (n:=11) (w:=0x8060802808b20401808ce45) (by decide +kernel))
private theorem s35339x0_1 : Sum (candidate 35339) 1 192 (-315) := checked (by decide +kernel)
private theorem s35339x1_2 : Sum (candidate 35339) 193 29 (-1093) := checked (by decide +kernel)
private theorem s35339x0_2 : Sum (candidate 35339) 1 221 (-1408) := join (a:=1) (n:=192) (m:=29) (z:=(-315)) (w:=(-1093)) s35339x0_1 s35339x1_2
private theorem p35339x0_1 : Sum (page 35339) 0 32 26062 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35339x1_2 : Sum (page 35339) 32 32 (-21070) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35339x0_2 : Sum (page 35339) 0 64 4992 := join (a:=0) (n:=32) (m:=32) (z:=26062) (w:=(-21070)) p35339x0_1 p35339x1_2
private theorem p35339x2_3 : Sum (page 35339) 64 32 (-26798) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35339x3_4 : Sum (page 35339) 96 29 37138 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35339x2_4 : Sum (page 35339) 64 61 10340 := join (a:=64) (n:=32) (m:=29) (z:=(-26798)) (w:=37138) p35339x2_3 p35339x3_4
private theorem p35339x0_4 : Sum (page 35339) 0 125 15332 := join (a:=0) (n:=64) (m:=61) (z:=4992) (w:=10340) p35339x0_2 p35339x2_4
private theorem r35339 : Mixed 35339 35340 := rect_one (certify (K:=221) (blocks:=125) (s:=(-1408)) (t:=15332) (by decide +kernel) s35339x0_2 p35339x0_4 (by decide +kernel))
private theorem g35339 : Mixed 35340 35353 := from_sparse (skip_interval (n:=13) (w:=0x80b8080604068080a100d8087604) (by decide +kernel))
private theorem s35353x0_1 : Sum (candidate 35353) 1 192 (-254) := checked (by decide +kernel)
private theorem s35353x1_2 : Sum (candidate 35353) 193 28 (-1164) := checked (by decide +kernel)
private theorem s35353x0_2 : Sum (candidate 35353) 1 220 (-1418) := join (a:=1) (n:=192) (m:=28) (z:=(-254)) (w:=(-1164)) s35353x0_1 s35353x1_2
private theorem p35353x0_1 : Sum (page 35353) 0 32 26037 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35353x1_2 : Sum (page 35353) 32 32 (-21004) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35353x0_2 : Sum (page 35353) 0 64 5033 := join (a:=0) (n:=32) (m:=32) (z:=26037) (w:=(-21004)) p35353x0_1 p35353x1_2
private theorem p35353x2_3 : Sum (page 35353) 64 32 (-26808) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35353x3_4 : Sum (page 35353) 96 29 37054 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35353x2_4 : Sum (page 35353) 64 61 10246 := join (a:=64) (n:=32) (m:=29) (z:=(-26808)) (w:=37054) p35353x2_3 p35353x3_4
private theorem p35353x0_4 : Sum (page 35353) 0 125 15279 := join (a:=0) (n:=64) (m:=61) (z:=5033) (w:=10246) p35353x0_2 p35353x2_4
private theorem r35353 : Mixed 35353 35354 := rect_one (certify (K:=220) (blocks:=125) (s:=(-1418)) (t:=15279) (by decide +kernel) s35353x0_2 p35353x0_4 (by decide +kernel))
private theorem g35353 : Mixed 35354 35363 := from_sparse (skip_interval (n:=9) (w:=0x2048802602038100602) (by decide +kernel))
private theorem s35363x0_1 : Sum (candidate 35363) 1 192 (-382) := checked (by decide +kernel)
private theorem s35363x1_2 : Sum (candidate 35363) 193 28 (-1137) := checked (by decide +kernel)
private theorem s35363x0_2 : Sum (candidate 35363) 1 220 (-1519) := join (a:=1) (n:=192) (m:=28) (z:=(-382)) (w:=(-1137)) s35363x0_1 s35363x1_2
private theorem p35363x0_1 : Sum (page 35363) 0 32 26071 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35363x1_2 : Sum (page 35363) 32 32 (-20953) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35363x0_2 : Sum (page 35363) 0 64 5118 := join (a:=0) (n:=32) (m:=32) (z:=26071) (w:=(-20953)) p35363x0_1 p35363x1_2
private theorem p35363x2_3 : Sum (page 35363) 64 32 (-26801) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35363x3_4 : Sum (page 35363) 96 29 37063 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35363x2_4 : Sum (page 35363) 64 61 10262 := join (a:=64) (n:=32) (m:=29) (z:=(-26801)) (w:=37063) p35363x2_3 p35363x3_4
private theorem p35363x0_4 : Sum (page 35363) 0 125 15380 := join (a:=0) (n:=64) (m:=61) (z:=5118) (w:=10262) p35363x0_2 p35363x2_4
private theorem r35363 : Mixed 35363 35364 := rect_one (certify (K:=220) (blocks:=125) (s:=(-1519)) (t:=15380) (by decide +kernel) s35363x0_2 p35363x0_4 (by decide +kernel))
private theorem g35363 : Mixed 35364 35381 := from_sparse (skip_interval (n:=17) (w:=0x40480822103e808060403808e208018080a04) (by decide +kernel))
private theorem s35381x0_1 : Sum (candidate 35381) 1 192 (-338) := checked (by decide +kernel)
private theorem s35381x1_2 : Sum (candidate 35381) 193 28 (-1089) := checked (by decide +kernel)
private theorem s35381x0_2 : Sum (candidate 35381) 1 220 (-1427) := join (a:=1) (n:=192) (m:=28) (z:=(-338)) (w:=(-1089)) s35381x0_1 s35381x1_2
private theorem p35381x0_1 : Sum (page 35381) 0 32 25996 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35381x1_2 : Sum (page 35381) 32 32 (-20963) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35381x0_2 : Sum (page 35381) 0 64 5033 := join (a:=0) (n:=32) (m:=32) (z:=25996) (w:=(-20963)) p35381x0_1 p35381x1_2
private theorem p35381x2_3 : Sum (page 35381) 64 32 (-26777) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35381x3_4 : Sum (page 35381) 96 29 37032 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35381x2_4 : Sum (page 35381) 64 61 10255 := join (a:=64) (n:=32) (m:=29) (z:=(-26777)) (w:=37032) p35381x2_3 p35381x3_4
private theorem p35381x0_4 : Sum (page 35381) 0 125 15288 := join (a:=0) (n:=64) (m:=61) (z:=5033) (w:=10255) p35381x0_2 p35381x2_4
private theorem r35381 : Mixed 35381 35382 := rect_one (certify (K:=220) (blocks:=125) (s:=(-1427)) (t:=15288) (by decide +kernel) s35381x0_2 p35381x0_4 (by decide +kernel))
private theorem g35381 : Mixed 35382 35393 := from_sparse (skip_interval (n:=11) (w:=0x1000602158101602018205202) (by decide +kernel))
private theorem s35393x0_1 : Sum (candidate 35393) 1 192 (-459) := checked (by decide +kernel)
private theorem s35393x1_2 : Sum (candidate 35393) 193 28 (-1105) := checked (by decide +kernel)
private theorem s35393x0_2 : Sum (candidate 35393) 1 220 (-1564) := join (a:=1) (n:=192) (m:=28) (z:=(-459)) (w:=(-1105)) s35393x0_1 s35393x1_2
private theorem p35393x0_1 : Sum (page 35393) 0 32 26054 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35393x1_2 : Sum (page 35393) 32 32 (-21072) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35393x0_2 : Sum (page 35393) 0 64 4982 := join (a:=0) (n:=32) (m:=32) (z:=26054) (w:=(-21072)) p35393x0_1 p35393x1_2
private theorem p35393x2_3 : Sum (page 35393) 64 32 (-26695) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35393x3_4 : Sum (page 35393) 96 29 37138 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35393x2_4 : Sum (page 35393) 64 61 10443 := join (a:=64) (n:=32) (m:=29) (z:=(-26695)) (w:=37138) p35393x2_3 p35393x3_4
private theorem p35393x0_4 : Sum (page 35393) 0 125 15425 := join (a:=0) (n:=64) (m:=61) (z:=4982) (w:=10443) p35393x0_2 p35393x2_4
private theorem r35393 : Mixed 35393 35394 := rect_one (certify (K:=220) (blocks:=125) (s:=(-1564)) (t:=15425) (by decide +kernel) s35393x0_2 p35393x0_4 (by decide +kernel))
private theorem g35393 : Mixed 35394 35401 := from_sparse (skip_interval (n:=7) (w:=0x200e02288100a02) (by decide +kernel))
private theorem s35401x0_1 : Sum (candidate 35401) 1 192 (-392) := checked (by decide +kernel)
private theorem s35401x1_2 : Sum (candidate 35401) 193 28 (-1090) := checked (by decide +kernel)
private theorem s35401x0_2 : Sum (candidate 35401) 1 220 (-1482) := join (a:=1) (n:=192) (m:=28) (z:=(-392)) (w:=(-1090)) s35401x0_1 s35401x1_2
private theorem p35401x0_1 : Sum (page 35401) 0 32 25983 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35401x1_2 : Sum (page 35401) 32 32 (-21019) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35401x0_2 : Sum (page 35401) 0 64 4964 := join (a:=0) (n:=32) (m:=32) (z:=25983) (w:=(-21019)) p35401x0_1 p35401x1_2
private theorem p35401x2_3 : Sum (page 35401) 64 32 (-26699) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35401x3_4 : Sum (page 35401) 96 29 37078 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35401x2_4 : Sum (page 35401) 64 61 10379 := join (a:=64) (n:=32) (m:=29) (z:=(-26699)) (w:=37078) p35401x2_3 p35401x3_4
private theorem p35401x0_4 : Sum (page 35401) 0 125 15343 := join (a:=0) (n:=64) (m:=61) (z:=4964) (w:=10379) p35401x0_2 p35401x2_4
private theorem r35401 : Mixed 35401 35402 := rect_one (certify (K:=220) (blocks:=125) (s:=(-1482)) (t:=15343) (by decide +kernel) s35401x0_2 p35401x0_4 (by decide +kernel))
private theorem g35401 : Mixed 35402 35407 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s35407x0_1 : Sum (candidate 35407) 1 192 (-393) := checked (by decide +kernel)
private theorem s35407x1_2 : Sum (candidate 35407) 193 28 (-1089) := checked (by decide +kernel)
private theorem s35407x0_2 : Sum (candidate 35407) 1 220 (-1482) := join (a:=1) (n:=192) (m:=28) (z:=(-393)) (w:=(-1089)) s35407x0_1 s35407x1_2
private theorem p35407x0_1 : Sum (page 35407) 0 32 25976 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35407x1_2 : Sum (page 35407) 32 32 (-20919) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35407x0_2 : Sum (page 35407) 0 64 5057 := join (a:=0) (n:=32) (m:=32) (z:=25976) (w:=(-20919)) p35407x0_1 p35407x1_2
private theorem p35407x2_3 : Sum (page 35407) 64 32 (-26745) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35407x3_4 : Sum (page 35407) 96 29 37031 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35407x2_4 : Sum (page 35407) 64 61 10286 := join (a:=64) (n:=32) (m:=29) (z:=(-26745)) (w:=37031) p35407x2_3 p35407x3_4
private theorem p35407x0_4 : Sum (page 35407) 0 125 15343 := join (a:=0) (n:=64) (m:=61) (z:=5057) (w:=10286) p35407x0_2 p35407x2_4
private theorem r35407 : Mixed 35407 35408 := rect_one (certify (K:=220) (blocks:=125) (s:=(-1482)) (t:=15343) (by decide +kernel) s35407x0_2 p35407x0_4 (by decide +kernel))
private theorem g35407 : Mixed 35408 35419 := from_sparse (skip_interval (n:=11) (w:=0x8d608048080e04088080610) (by decide +kernel))
private theorem s35419x0_1 : Sum (candidate 35419) 1 192 (-413) := checked (by decide +kernel)
private theorem s35419x1_2 : Sum (candidate 35419) 193 28 (-1091) := checked (by decide +kernel)
private theorem s35419x0_2 : Sum (candidate 35419) 1 220 (-1504) := join (a:=1) (n:=192) (m:=28) (z:=(-413)) (w:=(-1091)) s35419x0_1 s35419x1_2
private theorem p35419x0_1 : Sum (page 35419) 0 32 26016 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35419x1_2 : Sum (page 35419) 32 32 (-20901) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35419x0_2 : Sum (page 35419) 0 64 5115 := join (a:=0) (n:=32) (m:=32) (z:=26016) (w:=(-20901)) p35419x0_1 p35419x1_2
private theorem p35419x2_3 : Sum (page 35419) 64 32 (-26727) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35419x3_4 : Sum (page 35419) 96 29 36977 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35419x2_4 : Sum (page 35419) 64 61 10250 := join (a:=64) (n:=32) (m:=29) (z:=(-26727)) (w:=36977) p35419x2_3 p35419x3_4
private theorem p35419x0_4 : Sum (page 35419) 0 125 15365 := join (a:=0) (n:=64) (m:=61) (z:=5115) (w:=10250) p35419x0_2 p35419x2_4
private theorem r35419 : Mixed 35419 35420 := rect_one (certify (K:=220) (blocks:=125) (s:=(-1504)) (t:=15365) (by decide +kernel) s35419x0_2 p35419x0_4 (by decide +kernel))
private theorem g35419 : Mixed 35420 35423 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s35423x0_1 : Sum (candidate 35423) 1 192 (-439) := checked (by decide +kernel)
private theorem s35423x1_2 : Sum (candidate 35423) 193 28 (-1099) := checked (by decide +kernel)
private theorem s35423x0_2 : Sum (candidate 35423) 1 220 (-1538) := join (a:=1) (n:=192) (m:=28) (z:=(-439)) (w:=(-1099)) s35423x0_1 s35423x1_2
private theorem p35423x0_1 : Sum (page 35423) 0 32 26019 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35423x1_2 : Sum (page 35423) 32 32 (-20952) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35423x0_2 : Sum (page 35423) 0 64 5067 := join (a:=0) (n:=32) (m:=32) (z:=26019) (w:=(-20952)) p35423x0_1 p35423x1_2
private theorem p35423x2_3 : Sum (page 35423) 64 32 (-26691) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35423x3_4 : Sum (page 35423) 96 29 37023 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35423x2_4 : Sum (page 35423) 64 61 10332 := join (a:=64) (n:=32) (m:=29) (z:=(-26691)) (w:=37023) p35423x2_3 p35423x3_4
private theorem p35423x0_4 : Sum (page 35423) 0 125 15399 := join (a:=0) (n:=64) (m:=61) (z:=5067) (w:=10332) p35423x0_2 p35423x2_4
private theorem r35423 : Mixed 35423 35424 := rect_one (certify (K:=220) (blocks:=125) (s:=(-1538)) (t:=15399) (by decide +kernel) s35423x0_2 p35423x0_4 (by decide +kernel))
private theorem g35423 : Mixed 35424 35437 := from_sparse (skip_interval (n:=13) (w:=0x4028081208058088e04018083220) (by decide +kernel))
private theorem s35437x0_1 : Sum (candidate 35437) 1 192 (-424) := checked (by decide +kernel)
private theorem s35437x1_2 : Sum (candidate 35437) 193 28 (-1077) := checked (by decide +kernel)
private theorem s35437x0_2 : Sum (candidate 35437) 1 220 (-1501) := join (a:=1) (n:=192) (m:=28) (z:=(-424)) (w:=(-1077)) s35437x0_1 s35437x1_2
private theorem p35437x0_1 : Sum (page 35437) 0 32 25993 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35437x1_2 : Sum (page 35437) 32 32 (-20953) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35437x0_2 : Sum (page 35437) 0 64 5040 := join (a:=0) (n:=32) (m:=32) (z:=25993) (w:=(-20953)) p35437x0_1 p35437x1_2
private theorem p35437x2_3 : Sum (page 35437) 64 32 (-26719) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35437x3_4 : Sum (page 35437) 96 29 37041 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35437x2_4 : Sum (page 35437) 64 61 10322 := join (a:=64) (n:=32) (m:=29) (z:=(-26719)) (w:=37041) p35437x2_3 p35437x3_4
private theorem p35437x0_4 : Sum (page 35437) 0 125 15362 := join (a:=0) (n:=64) (m:=61) (z:=5040) (w:=10322) p35437x0_2 p35437x2_4
private theorem r35437 : Mixed 35437 35438 := rect_one (certify (K:=220) (blocks:=125) (s:=(-1501)) (t:=15362) (by decide +kernel) s35437x0_2 p35437x0_4 (by decide +kernel))
private theorem g35437 : Mixed 35438 35447 := from_sparse (skip_interval (n:=9) (w:=0x2018108602038400602) (by decide +kernel))
private theorem s35447x0_1 : Sum (candidate 35447) 1 192 (-423) := checked (by decide +kernel)
private theorem s35447x1_2 : Sum (candidate 35447) 193 28 (-1048) := checked (by decide +kernel)
private theorem s35447x0_2 : Sum (candidate 35447) 1 220 (-1471) := join (a:=1) (n:=192) (m:=28) (z:=(-423)) (w:=(-1048)) s35447x0_1 s35447x1_2
private theorem p35447x0_1 : Sum (page 35447) 0 32 26009 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35447x1_2 : Sum (page 35447) 32 32 (-20948) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35447x0_2 : Sum (page 35447) 0 64 5061 := join (a:=0) (n:=32) (m:=32) (z:=26009) (w:=(-20948)) p35447x0_1 p35447x1_2
private theorem p35447x2_3 : Sum (page 35447) 64 32 (-26738) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35447x3_4 : Sum (page 35447) 96 29 37009 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35447x2_4 : Sum (page 35447) 64 61 10271 := join (a:=64) (n:=32) (m:=29) (z:=(-26738)) (w:=37009) p35447x2_3 p35447x3_4
private theorem p35447x0_4 : Sum (page 35447) 0 125 15332 := join (a:=0) (n:=64) (m:=61) (z:=5061) (w:=10271) p35447x0_2 p35447x2_4
private theorem r35447 : Mixed 35447 35448 := rect_one (certify (K:=220) (blocks:=125) (s:=(-1471)) (t:=15332) (by decide +kernel) s35447x0_2 p35447x0_4 (by decide +kernel))
private theorem g35447 : Mixed 35448 35449 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s35449x0_1 : Sum (candidate 35449) 1 192 (-447) := checked (by decide +kernel)
private theorem s35449x1_2 : Sum (candidate 35449) 193 28 (-1053) := checked (by decide +kernel)
private theorem s35449x0_2 : Sum (candidate 35449) 1 220 (-1500) := join (a:=1) (n:=192) (m:=28) (z:=(-447)) (w:=(-1053)) s35449x0_1 s35449x1_2
private theorem p35449x0_1 : Sum (page 35449) 0 32 25983 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35449x1_2 : Sum (page 35449) 32 32 (-20938) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35449x0_2 : Sum (page 35449) 0 64 5045 := join (a:=0) (n:=32) (m:=32) (z:=25983) (w:=(-20938)) p35449x0_1 p35449x1_2
private theorem p35449x2_3 : Sum (page 35449) 64 32 (-26728) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35449x3_4 : Sum (page 35449) 96 29 37044 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35449x2_4 : Sum (page 35449) 64 61 10316 := join (a:=64) (n:=32) (m:=29) (z:=(-26728)) (w:=37044) p35449x2_3 p35449x3_4
private theorem p35449x0_4 : Sum (page 35449) 0 125 15361 := join (a:=0) (n:=64) (m:=61) (z:=5045) (w:=10316) p35449x0_2 p35449x2_4
private theorem r35449 : Mixed 35449 35450 := rect_one (certify (K:=220) (blocks:=125) (s:=(-1500)) (t:=15361) (by decide +kernel) s35449x0_2 p35449x0_4 (by decide +kernel))
private theorem g35449 : Mixed 35450 35461 := from_sparse (skip_interval (n:=11) (w:=0x10760201a000a023c8103602) (by decide +kernel))
private theorem s35461x0_1 : Sum (candidate 35461) 1 192 (-371) := checked (by decide +kernel)
private theorem s35461x1_2 : Sum (candidate 35461) 193 28 (-1073) := checked (by decide +kernel)
private theorem s35461x0_2 : Sum (candidate 35461) 1 220 (-1444) := join (a:=1) (n:=192) (m:=28) (z:=(-371)) (w:=(-1073)) s35461x0_1 s35461x1_2
private theorem p35461x0_1 : Sum (page 35461) 0 32 25957 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35461x1_2 : Sum (page 35461) 32 32 (-20919) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35461x0_2 : Sum (page 35461) 0 64 5038 := join (a:=0) (n:=32) (m:=32) (z:=25957) (w:=(-20919)) p35461x0_1 p35461x1_2
private theorem p35461x2_3 : Sum (page 35461) 64 32 (-26754) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35461x3_4 : Sum (page 35461) 96 29 37021 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35461x2_4 : Sum (page 35461) 64 61 10267 := join (a:=64) (n:=32) (m:=29) (z:=(-26754)) (w:=37021) p35461x2_3 p35461x3_4
private theorem p35461x0_4 : Sum (page 35461) 0 125 15305 := join (a:=0) (n:=64) (m:=61) (z:=5038) (w:=10267) p35461x0_2 p35461x2_4
private theorem r35461 : Mixed 35461 35462 := rect_one (certify (K:=220) (blocks:=125) (s:=(-1444)) (t:=15305) (by decide +kernel) s35461x0_2 p35461x0_4 (by decide +kernel))
private theorem g35461 : Mixed 35462 35491 := from_sparse (skip_interval (n:=29) (w:=0x20b8801202028100e02018202202068100602098409e02048103a02028200602) (by decide +kernel))
private theorem s35491x0_1 : Sum (candidate 35491) 1 192 (-377) := checked (by decide +kernel)
private theorem s35491x1_2 : Sum (candidate 35491) 193 28 (-1076) := checked (by decide +kernel)
private theorem s35491x0_2 : Sum (candidate 35491) 1 220 (-1453) := join (a:=1) (n:=192) (m:=28) (z:=(-377)) (w:=(-1076)) s35491x0_1 s35491x1_2
private theorem p35491x0_1 : Sum (page 35491) 0 32 25957 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35491x1_2 : Sum (page 35491) 32 32 (-20885) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35491x0_2 : Sum (page 35491) 0 64 5072 := join (a:=0) (n:=32) (m:=32) (z:=25957) (w:=(-20885)) p35491x0_1 p35491x1_2
private theorem p35491x2_3 : Sum (page 35491) 64 32 (-26665) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35491x3_4 : Sum (page 35491) 96 29 36907 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35491x2_4 : Sum (page 35491) 64 61 10242 := join (a:=64) (n:=32) (m:=29) (z:=(-26665)) (w:=36907) p35491x2_3 p35491x3_4
private theorem p35491x0_4 : Sum (page 35491) 0 125 15314 := join (a:=0) (n:=64) (m:=61) (z:=5072) (w:=10242) p35491x0_2 p35491x2_4
private theorem r35491 : Mixed 35491 35492 := rect_one (certify (K:=220) (blocks:=125) (s:=(-1453)) (t:=15314) (by decide +kernel) s35491x0_2 p35491x0_4 (by decide +kernel))
private theorem g35491 : Mixed 35492 35507 := from_sparse (skip_interval (n:=15) (w:=0x83610068090604018080e08028080604) (by decide +kernel))
private theorem s35507x0_1 : Sum (candidate 35507) 1 192 (-427) := checked (by decide +kernel)
private theorem s35507x1_2 : Sum (candidate 35507) 193 28 (-1027) := checked (by decide +kernel)
private theorem s35507x0_2 : Sum (candidate 35507) 1 220 (-1454) := join (a:=1) (n:=192) (m:=28) (z:=(-427)) (w:=(-1027)) s35507x0_1 s35507x1_2
private theorem p35507x0_1 : Sum (page 35507) 0 32 25955 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35507x1_2 : Sum (page 35507) 32 32 (-20955) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35507x0_2 : Sum (page 35507) 0 64 5000 := join (a:=0) (n:=32) (m:=32) (z:=25955) (w:=(-20955)) p35507x0_1 p35507x1_2
private theorem p35507x2_3 : Sum (page 35507) 64 32 (-26664) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35507x3_4 : Sum (page 35507) 96 29 36979 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35507x2_4 : Sum (page 35507) 64 61 10315 := join (a:=64) (n:=32) (m:=29) (z:=(-26664)) (w:=36979) p35507x2_3 p35507x3_4
private theorem p35507x0_4 : Sum (page 35507) 0 125 15315 := join (a:=0) (n:=64) (m:=61) (z:=5000) (w:=10315) p35507x0_2 p35507x2_4
private theorem r35507 : Mixed 35507 35508 := rect_one (certify (K:=220) (blocks:=125) (s:=(-1454)) (t:=15315) (by decide +kernel) s35507x0_2 p35507x0_4 (by decide +kernel))
private theorem g35507 : Mixed 35508 35509 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s35509x0_1 : Sum (candidate 35509) 1 192 (-434) := checked (by decide +kernel)
private theorem s35509x1_2 : Sum (candidate 35509) 193 28 (-1031) := checked (by decide +kernel)
private theorem s35509x0_2 : Sum (candidate 35509) 1 220 (-1465) := join (a:=1) (n:=192) (m:=28) (z:=(-434)) (w:=(-1031)) s35509x0_1 s35509x1_2
private theorem p35509x0_1 : Sum (page 35509) 0 32 25926 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35509x1_2 : Sum (page 35509) 32 32 (-20897) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35509x0_2 : Sum (page 35509) 0 64 5029 := join (a:=0) (n:=32) (m:=32) (z:=25926) (w:=(-20897)) p35509x0_1 p35509x1_2
private theorem p35509x2_3 : Sum (page 35509) 64 32 (-26637) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35509x3_4 : Sum (page 35509) 96 29 36934 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35509x2_4 : Sum (page 35509) 64 61 10297 := join (a:=64) (n:=32) (m:=29) (z:=(-26637)) (w:=36934) p35509x2_3 p35509x3_4
private theorem p35509x0_4 : Sum (page 35509) 0 125 15326 := join (a:=0) (n:=64) (m:=61) (z:=5029) (w:=10297) p35509x0_2 p35509x2_4
private theorem r35509 : Mixed 35509 35510 := rect_one (certify (K:=220) (blocks:=125) (s:=(-1465)) (t:=15326) (by decide +kernel) s35509x0_2 p35509x0_4 (by decide +kernel))
private theorem g35509 : Mixed 35510 35521 := from_sparse (skip_interval (n:=11) (w:=0x1001602018100a02088200602) (by decide +kernel))
private theorem s35521x0_1 : Sum (candidate 35521) 1 192 (-444) := checked (by decide +kernel)
private theorem s35521x1_2 : Sum (candidate 35521) 193 27 (-1100) := checked (by decide +kernel)
private theorem s35521x0_2 : Sum (candidate 35521) 1 219 (-1544) := join (a:=1) (n:=192) (m:=27) (z:=(-444)) (w:=(-1100)) s35521x0_1 s35521x1_2
private theorem p35521x0_1 : Sum (page 35521) 0 32 25933 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35521x1_2 : Sum (page 35521) 32 32 (-20852) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35521x0_2 : Sum (page 35521) 0 64 5081 := join (a:=0) (n:=32) (m:=32) (z:=25933) (w:=(-20852)) p35521x0_1 p35521x1_2
private theorem p35521x2_3 : Sum (page 35521) 64 32 (-26660) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35521x3_4 : Sum (page 35521) 96 29 36921 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35521x2_4 : Sum (page 35521) 64 61 10261 := join (a:=64) (n:=32) (m:=29) (z:=(-26660)) (w:=36921) p35521x2_3 p35521x3_4
private theorem p35521x0_4 : Sum (page 35521) 0 125 15342 := join (a:=0) (n:=64) (m:=61) (z:=5081) (w:=10261) p35521x0_2 p35521x2_4
private theorem r35521 : Mixed 35521 35522 := rect_one (certify (K:=219) (blocks:=125) (s:=(-1544)) (t:=15342) (by decide +kernel) s35521x0_2 p35521x0_4 (by decide +kernel))
private theorem g35521 : Mixed 35522 35527 := from_sparse (skip_interval (n:=5) (w:=0x20c8101202) (by decide +kernel))
private theorem s35527x0_1 : Sum (candidate 35527) 1 192 (-421) := checked (by decide +kernel)
private theorem s35527x1_2 : Sum (candidate 35527) 193 27 (-1091) := checked (by decide +kernel)
private theorem s35527x0_2 : Sum (candidate 35527) 1 219 (-1512) := join (a:=1) (n:=192) (m:=27) (z:=(-421)) (w:=(-1091)) s35527x0_1 s35527x1_2
private theorem p35527x0_1 : Sum (page 35527) 0 32 25972 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35527x1_2 : Sum (page 35527) 32 32 (-20951) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35527x0_2 : Sum (page 35527) 0 64 5021 := join (a:=0) (n:=32) (m:=32) (z:=25972) (w:=(-20951)) p35527x0_1 p35527x1_2
private theorem p35527x2_3 : Sum (page 35527) 64 32 (-26616) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35527x3_4 : Sum (page 35527) 96 29 36905 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35527x2_4 : Sum (page 35527) 64 61 10289 := join (a:=64) (n:=32) (m:=29) (z:=(-26616)) (w:=36905) p35527x2_3 p35527x3_4
private theorem p35527x0_4 : Sum (page 35527) 0 125 15310 := join (a:=0) (n:=64) (m:=61) (z:=5021) (w:=10289) p35527x0_2 p35527x2_4
private theorem r35527 : Mixed 35527 35528 := rect_one (certify (K:=219) (blocks:=125) (s:=(-1512)) (t:=15310) (by decide +kernel) s35527x0_2 p35527x0_4 (by decide +kernel))
private theorem g35527 : Mixed 35528 35531 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s35531x0_1 : Sum (candidate 35531) 1 192 (-422) := checked (by decide +kernel)
private theorem s35531x1_2 : Sum (candidate 35531) 193 27 (-1065) := checked (by decide +kernel)
private theorem s35531x0_2 : Sum (candidate 35531) 1 219 (-1487) := join (a:=1) (n:=192) (m:=27) (z:=(-422)) (w:=(-1065)) s35531x0_1 s35531x1_2
private theorem p35531x0_1 : Sum (page 35531) 0 32 25874 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35531x1_2 : Sum (page 35531) 32 32 (-20903) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35531x0_2 : Sum (page 35531) 0 64 4971 := join (a:=0) (n:=32) (m:=32) (z:=25874) (w:=(-20903)) p35531x0_1 p35531x1_2
private theorem p35531x2_3 : Sum (page 35531) 64 32 (-26597) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35531x3_4 : Sum (page 35531) 96 29 36911 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35531x2_4 : Sum (page 35531) 64 61 10314 := join (a:=64) (n:=32) (m:=29) (z:=(-26597)) (w:=36911) p35531x2_3 p35531x3_4
private theorem p35531x0_4 : Sum (page 35531) 0 125 15285 := join (a:=0) (n:=64) (m:=61) (z:=4971) (w:=10314) p35531x0_2 p35531x2_4
private theorem r35531 : Mixed 35531 35532 := rect_one (certify (K:=219) (blocks:=125) (s:=(-1487)) (t:=15285) (by decide +kernel) s35531x0_2 p35531x0_4 (by decide +kernel))
private theorem g35531 : Mixed 35532 35533 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s35533x0_1 : Sum (candidate 35533) 1 192 (-411) := checked (by decide +kernel)
private theorem s35533x1_2 : Sum (candidate 35533) 193 27 (-1081) := checked (by decide +kernel)
private theorem s35533x0_2 : Sum (candidate 35533) 1 219 (-1492) := join (a:=1) (n:=192) (m:=27) (z:=(-411)) (w:=(-1081)) s35533x0_1 s35533x1_2
private theorem p35533x0_1 : Sum (page 35533) 0 32 25868 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35533x1_2 : Sum (page 35533) 32 32 (-20851) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35533x0_2 : Sum (page 35533) 0 64 5017 := join (a:=0) (n:=32) (m:=32) (z:=25868) (w:=(-20851)) p35533x0_1 p35533x1_2
private theorem p35533x2_3 : Sum (page 35533) 64 32 (-26622) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35533x3_4 : Sum (page 35533) 96 29 36895 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35533x2_4 : Sum (page 35533) 64 61 10273 := join (a:=64) (n:=32) (m:=29) (z:=(-26622)) (w:=36895) p35533x2_3 p35533x3_4
private theorem p35533x0_4 : Sum (page 35533) 0 125 15290 := join (a:=0) (n:=64) (m:=61) (z:=5017) (w:=10273) p35533x0_2 p35533x2_4
private theorem r35533 : Mixed 35533 35534 := rect_one (certify (K:=219) (blocks:=125) (s:=(-1492)) (t:=15290) (by decide +kernel) s35533x0_2 p35533x0_4 (by decide +kernel))
private theorem g35533 : Mixed 35534 35537 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s35537x0_1 : Sum (candidate 35537) 1 192 (-349) := checked (by decide +kernel)
private theorem s35537x1_2 : Sum (candidate 35537) 193 27 (-1103) := checked (by decide +kernel)
private theorem s35537x0_2 : Sum (candidate 35537) 1 219 (-1452) := join (a:=1) (n:=192) (m:=27) (z:=(-349)) (w:=(-1103)) s35537x0_1 s35537x1_2
private theorem p35537x0_1 : Sum (page 35537) 0 32 25860 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35537x1_2 : Sum (page 35537) 32 32 (-20833) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35537x0_2 : Sum (page 35537) 0 64 5027 := join (a:=0) (n:=32) (m:=32) (z:=25860) (w:=(-20833)) p35537x0_1 p35537x1_2
private theorem p35537x2_3 : Sum (page 35537) 64 32 (-26646) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35537x3_4 : Sum (page 35537) 96 29 36869 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35537x2_4 : Sum (page 35537) 64 61 10223 := join (a:=64) (n:=32) (m:=29) (z:=(-26646)) (w:=36869) p35537x2_3 p35537x3_4
private theorem p35537x0_4 : Sum (page 35537) 0 125 15250 := join (a:=0) (n:=64) (m:=61) (z:=5027) (w:=10223) p35537x0_2 p35537x2_4
private theorem r35537 : Mixed 35537 35538 := rect_one (certify (K:=219) (blocks:=125) (s:=(-1452)) (t:=15250) (by decide +kernel) s35537x0_2 p35537x0_4 (by decide +kernel))
private theorem g35537 : Mixed 35538 35543 := from_sparse (skip_interval (n:=5) (w:=0x2048100e02) (by decide +kernel))
private theorem s35543x0_1 : Sum (candidate 35543) 1 192 (-387) := checked (by decide +kernel)
private theorem s35543x1_2 : Sum (candidate 35543) 193 27 (-1064) := checked (by decide +kernel)
private theorem s35543x0_2 : Sum (candidate 35543) 1 219 (-1451) := join (a:=1) (n:=192) (m:=27) (z:=(-387)) (w:=(-1064)) s35543x0_1 s35543x1_2
private theorem p35543x0_1 : Sum (page 35543) 0 32 25933 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35543x1_2 : Sum (page 35543) 32 32 (-20885) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35543x0_2 : Sum (page 35543) 0 64 5048 := join (a:=0) (n:=32) (m:=32) (z:=25933) (w:=(-20885)) p35543x0_1 p35543x1_2
private theorem p35543x2_3 : Sum (page 35543) 64 32 (-26650) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35543x3_4 : Sum (page 35543) 96 29 36851 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35543x2_4 : Sum (page 35543) 64 61 10201 := join (a:=64) (n:=32) (m:=29) (z:=(-26650)) (w:=36851) p35543x2_3 p35543x3_4
private theorem p35543x0_4 : Sum (page 35543) 0 125 15249 := join (a:=0) (n:=64) (m:=61) (z:=5048) (w:=10201) p35543x0_2 p35543x2_4
private theorem r35543 : Mixed 35543 35544 := rect_one (certify (K:=219) (blocks:=125) (s:=(-1451)) (t:=15249) (by decide +kernel) s35543x0_2 p35543x0_4 (by decide +kernel))
private theorem g35543 : Mixed 35544 35569 := from_sparse (skip_interval (n:=25) (w:=0x10038080604058085608288084a04028080620248082604018080a08) (by decide +kernel))
private theorem s35569x0_1 : Sum (candidate 35569) 1 192 (-416) := checked (by decide +kernel)
private theorem s35569x1_2 : Sum (candidate 35569) 193 27 (-1061) := checked (by decide +kernel)
private theorem s35569x0_2 : Sum (candidate 35569) 1 219 (-1477) := join (a:=1) (n:=192) (m:=27) (z:=(-416)) (w:=(-1061)) s35569x0_1 s35569x1_2
private theorem p35569x0_1 : Sum (page 35569) 0 32 25886 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35569x1_2 : Sum (page 35569) 32 32 (-20847) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35569x0_2 : Sum (page 35569) 0 64 5039 := join (a:=0) (n:=32) (m:=32) (z:=25886) (w:=(-20847)) p35569x0_1 p35569x1_2
private theorem p35569x2_3 : Sum (page 35569) 64 32 (-26643) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35569x3_4 : Sum (page 35569) 96 29 36879 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35569x2_4 : Sum (page 35569) 64 61 10236 := join (a:=64) (n:=32) (m:=29) (z:=(-26643)) (w:=36879) p35569x2_3 p35569x3_4
private theorem p35569x0_4 : Sum (page 35569) 0 125 15275 := join (a:=0) (n:=64) (m:=61) (z:=5039) (w:=10236) p35569x0_2 p35569x2_4
private theorem r35569 : Mixed 35569 35570 := rect_one (certify (K:=219) (blocks:=125) (s:=(-1477)) (t:=15275) (by decide +kernel) s35569x0_2 p35569x0_4 (by decide +kernel))
private theorem g35569 : Mixed 35570 35573 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s35573x0_1 : Sum (candidate 35573) 1 192 (-432) := checked (by decide +kernel)
private theorem s35573x1_2 : Sum (candidate 35573) 193 27 (-1062) := checked (by decide +kernel)
private theorem s35573x0_2 : Sum (candidate 35573) 1 219 (-1494) := join (a:=1) (n:=192) (m:=27) (z:=(-432)) (w:=(-1062)) s35573x0_1 s35573x1_2
private theorem p35573x0_1 : Sum (page 35573) 0 32 25892 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35573x1_2 : Sum (page 35573) 32 32 (-20865) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35573x0_2 : Sum (page 35573) 0 64 5027 := join (a:=0) (n:=32) (m:=32) (z:=25892) (w:=(-20865)) p35573x0_1 p35573x1_2
private theorem p35573x2_3 : Sum (page 35573) 64 32 (-26630) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35573x3_4 : Sum (page 35573) 96 29 36895 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35573x2_4 : Sum (page 35573) 64 61 10265 := join (a:=64) (n:=32) (m:=29) (z:=(-26630)) (w:=36895) p35573x2_3 p35573x3_4
private theorem p35573x0_4 : Sum (page 35573) 0 125 15292 := join (a:=0) (n:=64) (m:=61) (z:=5027) (w:=10265) p35573x0_2 p35573x2_4
private theorem r35573 : Mixed 35573 35574 := rect_one (certify (K:=219) (blocks:=125) (s:=(-1494)) (t:=15292) (by decide +kernel) s35573x0_2 p35573x0_4 (by decide +kernel))
private theorem g35573 : Mixed 35574 35591 := from_sparse (skip_interval (n:=17) (w:=0x201810260202a2c0602038105e02048203202) (by decide +kernel))
private theorem s35591x0_1 : Sum (candidate 35591) 1 192 (-395) := checked (by decide +kernel)
private theorem s35591x1_2 : Sum (candidate 35591) 193 27 (-1036) := checked (by decide +kernel)
private theorem s35591x0_2 : Sum (candidate 35591) 1 219 (-1431) := join (a:=1) (n:=192) (m:=27) (z:=(-395)) (w:=(-1036)) s35591x0_1 s35591x1_2
private theorem p35591x0_1 : Sum (page 35591) 0 32 25854 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35591x1_2 : Sum (page 35591) 32 32 (-20813) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35591x0_2 : Sum (page 35591) 0 64 5041 := join (a:=0) (n:=32) (m:=32) (z:=25854) (w:=(-20813)) p35591x0_1 p35591x1_2
private theorem p35591x2_3 : Sum (page 35591) 64 32 (-26653) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35591x3_4 : Sum (page 35591) 96 29 36841 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35591x2_4 : Sum (page 35591) 64 61 10188 := join (a:=64) (n:=32) (m:=29) (z:=(-26653)) (w:=36841) p35591x2_3 p35591x3_4
private theorem p35591x0_4 : Sum (page 35591) 0 125 15229 := join (a:=0) (n:=64) (m:=61) (z:=5041) (w:=10188) p35591x0_2 p35591x2_4
private theorem r35591 : Mixed 35591 35592 := rect_one (certify (K:=219) (blocks:=125) (s:=(-1431)) (t:=15229) (by decide +kernel) s35591x0_2 p35591x0_4 (by decide +kernel))
private theorem g35591 : Mixed 35592 35593 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s35593x0_1 : Sum (candidate 35593) 1 192 (-419) := checked (by decide +kernel)
private theorem s35593x1_2 : Sum (candidate 35593) 193 27 (-1042) := checked (by decide +kernel)
private theorem s35593x0_2 : Sum (candidate 35593) 1 219 (-1461) := join (a:=1) (n:=192) (m:=27) (z:=(-419)) (w:=(-1042)) s35593x0_1 s35593x1_2
private theorem p35593x0_1 : Sum (page 35593) 0 32 25847 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35593x1_2 : Sum (page 35593) 32 32 (-20824) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35593x0_2 : Sum (page 35593) 0 64 5023 := join (a:=0) (n:=32) (m:=32) (z:=25847) (w:=(-20824)) p35593x0_1 p35593x1_2
private theorem p35593x2_3 : Sum (page 35593) 64 32 (-26636) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35593x3_4 : Sum (page 35593) 96 29 36872 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35593x2_4 : Sum (page 35593) 64 61 10236 := join (a:=64) (n:=32) (m:=29) (z:=(-26636)) (w:=36872) p35593x2_3 p35593x3_4
private theorem p35593x0_4 : Sum (page 35593) 0 125 15259 := join (a:=0) (n:=64) (m:=61) (z:=5023) (w:=10236) p35593x0_2 p35593x2_4
private theorem r35593 : Mixed 35593 35594 := rect_one (certify (K:=219) (blocks:=125) (s:=(-1461)) (t:=15259) (by decide +kernel) s35593x0_2 p35593x0_4 (by decide +kernel))
private theorem g35593 : Mixed 35594 35597 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s35597x0_1 : Sum (candidate 35597) 1 192 (-419) := checked (by decide +kernel)
private theorem s35597x1_2 : Sum (candidate 35597) 193 27 (-1044) := checked (by decide +kernel)
private theorem s35597x0_2 : Sum (candidate 35597) 1 219 (-1463) := join (a:=1) (n:=192) (m:=27) (z:=(-419)) (w:=(-1044)) s35597x0_1 s35597x1_2
private theorem p35597x0_1 : Sum (page 35597) 0 32 25840 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35597x1_2 : Sum (page 35597) 32 32 (-20854) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35597x0_2 : Sum (page 35597) 0 64 4986 := join (a:=0) (n:=32) (m:=32) (z:=25840) (w:=(-20854)) p35597x0_1 p35597x1_2
private theorem p35597x2_3 : Sum (page 35597) 64 32 (-26598) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35597x3_4 : Sum (page 35597) 96 29 36873 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35597x2_4 : Sum (page 35597) 64 61 10275 := join (a:=64) (n:=32) (m:=29) (z:=(-26598)) (w:=36873) p35597x2_3 p35597x3_4
private theorem p35597x0_4 : Sum (page 35597) 0 125 15261 := join (a:=0) (n:=64) (m:=61) (z:=4986) (w:=10275) p35597x0_2 p35597x2_4
private theorem r35597 : Mixed 35597 35598 := rect_one (certify (K:=219) (blocks:=125) (s:=(-1463)) (t:=15261) (by decide +kernel) s35597x0_2 p35597x0_4 (by decide +kernel))
private theorem g35597 : Mixed 35598 35603 := from_sparse (skip_interval (n:=5) (w:=0x201840c202) (by decide +kernel))
private theorem s35603x0_1 : Sum (candidate 35603) 1 192 (-412) := checked (by decide +kernel)
private theorem s35603x1_2 : Sum (candidate 35603) 193 27 (-1047) := checked (by decide +kernel)
private theorem s35603x0_2 : Sum (candidate 35603) 1 219 (-1459) := join (a:=1) (n:=192) (m:=27) (z:=(-412)) (w:=(-1047)) s35603x0_1 s35603x1_2
private theorem p35603x0_1 : Sum (page 35603) 0 32 25864 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35603x1_2 : Sum (page 35603) 32 32 (-20837) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35603x0_2 : Sum (page 35603) 0 64 5027 := join (a:=0) (n:=32) (m:=32) (z:=25864) (w:=(-20837)) p35603x0_1 p35603x1_2
private theorem p35603x2_3 : Sum (page 35603) 64 32 (-26645) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35603x3_4 : Sum (page 35603) 96 29 36875 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35603x2_4 : Sum (page 35603) 64 61 10230 := join (a:=64) (n:=32) (m:=29) (z:=(-26645)) (w:=36875) p35603x2_3 p35603x3_4
private theorem p35603x0_4 : Sum (page 35603) 0 125 15257 := join (a:=0) (n:=64) (m:=61) (z:=5027) (w:=10230) p35603x0_2 p35603x2_4
private theorem r35603 : Mixed 35603 35604 := rect_one (certify (K:=219) (blocks:=125) (s:=(-1459)) (t:=15257) (by decide +kernel) s35603x0_2 p35603x0_4 (by decide +kernel))
private theorem g35603 : Mixed 35604 35617 := from_sparse (skip_interval (n:=13) (w:=0x200280836044a8080e08018080a04) (by decide +kernel))
private theorem s35617x0_1 : Sum (candidate 35617) 1 192 (-447) := checked (by decide +kernel)
private theorem s35617x1_2 : Sum (candidate 35617) 193 27 (-1031) := checked (by decide +kernel)
private theorem s35617x0_2 : Sum (candidate 35617) 1 219 (-1478) := join (a:=1) (n:=192) (m:=27) (z:=(-447)) (w:=(-1031)) s35617x0_1 s35617x1_2
private theorem p35617x0_1 : Sum (page 35617) 0 32 25843 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35617x1_2 : Sum (page 35617) 32 32 (-20804) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35617x0_2 : Sum (page 35617) 0 64 5039 := join (a:=0) (n:=32) (m:=32) (z:=25843) (w:=(-20804)) p35617x0_1 p35617x1_2
private theorem p35617x2_3 : Sum (page 35617) 64 32 (-26577) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35617x3_4 : Sum (page 35617) 96 29 36814 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35617x2_4 : Sum (page 35617) 64 61 10237 := join (a:=64) (n:=32) (m:=29) (z:=(-26577)) (w:=36814) p35617x2_3 p35617x3_4
private theorem p35617x0_4 : Sum (page 35617) 0 125 15276 := join (a:=0) (n:=64) (m:=61) (z:=5039) (w:=10237) p35617x0_2 p35617x2_4
private theorem r35617 : Mixed 35617 35618 := rect_one (certify (K:=219) (blocks:=125) (s:=(-1478)) (t:=15276) (by decide +kernel) s35617x0_2 p35617x0_4 (by decide +kernel))
private theorem g35617 : Mixed 35618 35671 := from_sparse (skip_interval (n:=53) (w:=0x21a81036020284026020181152025a8200602328100e020490056020281006020e8213a02018100a02068401202058102e02018206202598100602) (by decide +kernel))
private theorem s35671x0_1 : Sum (candidate 35671) 1 192 (-443) := checked (by decide +kernel)
private theorem s35671x1_2 : Sum (candidate 35671) 193 27 (-972) := checked (by decide +kernel)
private theorem s35671x0_2 : Sum (candidate 35671) 1 219 (-1415) := join (a:=1) (n:=192) (m:=27) (z:=(-443)) (w:=(-972)) s35671x0_1 s35671x1_2
private theorem p35671x0_1 : Sum (page 35671) 0 32 25767 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35671x1_2 : Sum (page 35671) 32 32 (-20774) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35671x0_2 : Sum (page 35671) 0 64 4993 := join (a:=0) (n:=32) (m:=32) (z:=25767) (w:=(-20774)) p35671x0_1 p35671x1_2
private theorem p35671x2_3 : Sum (page 35671) 64 32 (-26537) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35671x3_4 : Sum (page 35671) 96 29 36757 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35671x2_4 : Sum (page 35671) 64 61 10220 := join (a:=64) (n:=32) (m:=29) (z:=(-26537)) (w:=36757) p35671x2_3 p35671x3_4
private theorem p35671x0_4 : Sum (page 35671) 0 125 15213 := join (a:=0) (n:=64) (m:=61) (z:=4993) (w:=10220) p35671x0_2 p35671x2_4
private theorem r35671 : Mixed 35671 35672 := rect_one (certify (K:=219) (blocks:=125) (s:=(-1415)) (t:=15213) (by decide +kernel) s35671x0_2 p35671x0_4 (by decide +kernel))
private theorem g35671 : Mixed 35672 35677 := from_sparse (skip_interval (n:=5) (w:=0x40c8080608) (by decide +kernel))
private theorem s35677x0_1 : Sum (candidate 35677) 1 192 (-389) := checked (by decide +kernel)
private theorem s35677x1_2 : Sum (candidate 35677) 193 26 (-1068) := checked (by decide +kernel)
private theorem s35677x0_2 : Sum (candidate 35677) 1 218 (-1457) := join (a:=1) (n:=192) (m:=26) (z:=(-389)) (w:=(-1068)) s35677x0_1 s35677x1_2
private theorem p35677x0_1 : Sum (page 35677) 0 32 25825 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35677x1_2 : Sum (page 35677) 32 32 (-20810) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35677x0_2 : Sum (page 35677) 0 64 5015 := join (a:=0) (n:=32) (m:=32) (z:=25825) (w:=(-20810)) p35677x0_1 p35677x1_2
private theorem p35677x2_3 : Sum (page 35677) 64 32 (-26542) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35677x3_4 : Sum (page 35677) 96 29 36719 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35677x2_4 : Sum (page 35677) 64 61 10177 := join (a:=64) (n:=32) (m:=29) (z:=(-26542)) (w:=36719) p35677x2_3 p35677x3_4
private theorem p35677x0_4 : Sum (page 35677) 0 125 15192 := join (a:=0) (n:=64) (m:=61) (z:=5015) (w:=10177) p35677x0_2 p35677x2_4
private theorem r35677 : Mixed 35677 35678 := rect_one (certify (K:=218) (blocks:=125) (s:=(-1457)) (t:=15192) (by decide +kernel) s35677x0_2 p35677x0_4 (by decide +kernel))
private theorem g35677 : Mixed 35678 35729 := from_sparse (skip_interval (n:=51) (w:=0x4006020c8111602188202e0205810060223a001a02018100e02028201202098103a02018400a020381006022c820fe020481022020f8800602) (by decide +kernel))
private theorem s35729x0_1 : Sum (candidate 35729) 1 192 (-503) := checked (by decide +kernel)
private theorem s35729x1_2 : Sum (candidate 35729) 193 28 (-852) := checked (by decide +kernel)
private theorem s35729x0_2 : Sum (candidate 35729) 1 220 (-1355) := join (a:=1) (n:=192) (m:=28) (z:=(-503)) (w:=(-852)) s35729x0_1 s35729x1_2
private theorem p35729x0_1 : Sum (page 35729) 0 32 25731 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35729x1_2 : Sum (page 35729) 32 32 (-20712) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35729x0_2 : Sum (page 35729) 0 64 5019 := join (a:=0) (n:=32) (m:=32) (z:=25731) (w:=(-20712)) p35729x0_1 p35729x1_2
private theorem p35729x2_3 : Sum (page 35729) 64 32 (-26513) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35729x3_4 : Sum (page 35729) 96 28 29010 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35729x2_4 : Sum (page 35729) 64 60 2497 := join (a:=64) (n:=32) (m:=28) (z:=(-26513)) (w:=29010) p35729x2_3 p35729x3_4
private theorem p35729x0_4 : Sum (page 35729) 0 124 7516 := join (a:=0) (n:=64) (m:=60) (z:=5019) (w:=2497) p35729x0_2 p35729x2_4
private theorem r35729 : Mixed 35729 35730 := rect_one (certify (K:=220) (blocks:=124) (s:=(-1355)) (t:=7516) (by decide +kernel) s35729x0_2 p35729x0_4 (by decide +kernel))
private theorem g35729 : Mixed 35730 35731 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s35731x0_1 : Sum (candidate 35731) 1 192 (-472) := checked (by decide +kernel)
private theorem s35731x1_2 : Sum (candidate 35731) 193 28 (-856) := checked (by decide +kernel)
private theorem s35731x0_2 : Sum (candidate 35731) 1 220 (-1328) := join (a:=1) (n:=192) (m:=28) (z:=(-472)) (w:=(-856)) s35731x0_1 s35731x1_2
private theorem p35731x0_1 : Sum (page 35731) 0 32 25724 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35731x1_2 : Sum (page 35731) 32 32 (-20735) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35731x0_2 : Sum (page 35731) 0 64 4989 := join (a:=0) (n:=32) (m:=32) (z:=25724) (w:=(-20735)) p35731x0_1 p35731x1_2
private theorem p35731x2_3 : Sum (page 35731) 64 32 (-26497) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35731x3_4 : Sum (page 35731) 96 28 28997 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35731x2_4 : Sum (page 35731) 64 60 2500 := join (a:=64) (n:=32) (m:=28) (z:=(-26497)) (w:=28997) p35731x2_3 p35731x3_4
private theorem p35731x0_4 : Sum (page 35731) 0 124 7489 := join (a:=0) (n:=64) (m:=60) (z:=4989) (w:=2500) p35731x0_2 p35731x2_4
private theorem r35731 : Mixed 35731 35732 := rect_one (certify (K:=220) (blocks:=124) (s:=(-1328)) (t:=7489) (by decide +kernel) s35731x0_2 p35731x0_4 (by decide +kernel))
private theorem g35731 : Mixed 35732 35747 := from_sparse (skip_interval (n:=15) (w:=0x806200f808ce04048081a08028080604) (by decide +kernel))
private theorem s35747x0_1 : Sum (candidate 35747) 1 192 (-537) := checked (by decide +kernel)
private theorem s35747x1_2 : Sum (candidate 35747) 193 28 (-861) := checked (by decide +kernel)
private theorem s35747x0_2 : Sum (candidate 35747) 1 220 (-1398) := join (a:=1) (n:=192) (m:=28) (z:=(-537)) (w:=(-861)) s35747x0_1 s35747x1_2
private theorem p35747x0_1 : Sum (page 35747) 0 32 25743 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35747x1_2 : Sum (page 35747) 32 32 (-20744) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35747x0_2 : Sum (page 35747) 0 64 4999 := join (a:=0) (n:=32) (m:=32) (z:=25743) (w:=(-20744)) p35747x0_1 p35747x1_2
private theorem p35747x2_3 : Sum (page 35747) 64 32 (-26444) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35747x3_4 : Sum (page 35747) 96 28 29004 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35747x2_4 : Sum (page 35747) 64 60 2560 := join (a:=64) (n:=32) (m:=28) (z:=(-26444)) (w:=29004) p35747x2_3 p35747x3_4
private theorem p35747x0_4 : Sum (page 35747) 0 124 7559 := join (a:=0) (n:=64) (m:=60) (z:=4999) (w:=2560) p35747x0_2 p35747x2_4
private theorem r35747 : Mixed 35747 35748 := rect_one (certify (K:=220) (blocks:=124) (s:=(-1398)) (t:=7559) (by decide +kernel) s35747x0_2 p35747x0_4 (by decide +kernel))
private theorem g35747 : Mixed 35748 35753 := from_sparse (skip_interval (n:=5) (w:=0x8018080e04) (by decide +kernel))
private theorem s35753x0_1 : Sum (candidate 35753) 1 192 (-559) := checked (by decide +kernel)
private theorem s35753x1_2 : Sum (candidate 35753) 193 28 (-885) := checked (by decide +kernel)
private theorem s35753x0_2 : Sum (candidate 35753) 1 220 (-1444) := join (a:=1) (n:=192) (m:=28) (z:=(-559)) (w:=(-885)) s35753x0_1 s35753x1_2
private theorem p35753x0_1 : Sum (page 35753) 0 32 25803 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35753x1_2 : Sum (page 35753) 32 32 (-20754) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35753x0_2 : Sum (page 35753) 0 64 5049 := join (a:=0) (n:=32) (m:=32) (z:=25803) (w:=(-20754)) p35753x0_1 p35753x1_2
private theorem p35753x2_3 : Sum (page 35753) 64 32 (-26438) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35753x3_4 : Sum (page 35753) 96 28 28994 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35753x2_4 : Sum (page 35753) 64 60 2556 := join (a:=64) (n:=32) (m:=28) (z:=(-26438)) (w:=28994) p35753x2_3 p35753x3_4
private theorem p35753x0_4 : Sum (page 35753) 0 124 7605 := join (a:=0) (n:=64) (m:=60) (z:=5049) (w:=2556) p35753x0_2 p35753x2_4
private theorem r35753 : Mixed 35753 35754 := rect_one (certify (K:=220) (blocks:=124) (s:=(-1444)) (t:=7605) (by decide +kernel) s35753x0_2 p35753x0_4 (by decide +kernel))
private theorem g35753 : Mixed 35754 35759 := from_sparse (skip_interval (n:=5) (w:=0x2048100a02) (by decide +kernel))
private theorem s35759x0_1 : Sum (candidate 35759) 1 192 (-521) := checked (by decide +kernel)
private theorem s35759x1_2 : Sum (candidate 35759) 193 28 (-858) := checked (by decide +kernel)
private theorem s35759x0_2 : Sum (candidate 35759) 1 220 (-1379) := join (a:=1) (n:=192) (m:=28) (z:=(-521)) (w:=(-858)) s35759x0_1 s35759x1_2
private theorem p35759x0_1 : Sum (page 35759) 0 32 25729 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35759x1_2 : Sum (page 35759) 32 32 (-20774) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35759x0_2 : Sum (page 35759) 0 64 4955 := join (a:=0) (n:=32) (m:=32) (z:=25729) (w:=(-20774)) p35759x0_1 p35759x1_2
private theorem p35759x2_3 : Sum (page 35759) 64 32 (-26449) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35759x3_4 : Sum (page 35759) 96 28 29034 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35759x2_4 : Sum (page 35759) 64 60 2585 := join (a:=64) (n:=32) (m:=28) (z:=(-26449)) (w:=29034) p35759x2_3 p35759x3_4
private theorem p35759x0_4 : Sum (page 35759) 0 124 7540 := join (a:=0) (n:=64) (m:=60) (z:=4955) (w:=2585) p35759x0_2 p35759x2_4
private theorem r35759 : Mixed 35759 35760 := rect_one (certify (K:=220) (blocks:=124) (s:=(-1379)) (t:=7540) (by decide +kernel) s35759x0_2 p35759x0_4 (by decide +kernel))
private theorem g35759 : Mixed 35760 35771 := from_sparse (skip_interval (n:=11) (w:=0x80608178080a04018081610) (by decide +kernel))
private theorem s35771x0_1 : Sum (candidate 35771) 1 192 (-503) := checked (by decide +kernel)
private theorem s35771x1_2 : Sum (candidate 35771) 193 28 (-835) := checked (by decide +kernel)
private theorem s35771x0_2 : Sum (candidate 35771) 1 220 (-1338) := join (a:=1) (n:=192) (m:=28) (z:=(-503)) (w:=(-835)) s35771x0_1 s35771x1_2
private theorem p35771x0_1 : Sum (page 35771) 0 32 25714 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35771x1_2 : Sum (page 35771) 32 32 (-20800) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35771x0_2 : Sum (page 35771) 0 64 4914 := join (a:=0) (n:=32) (m:=32) (z:=25714) (w:=(-20800)) p35771x0_1 p35771x1_2
private theorem p35771x2_3 : Sum (page 35771) 64 32 (-26401) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35771x3_4 : Sum (page 35771) 96 28 28986 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35771x2_4 : Sum (page 35771) 64 60 2585 := join (a:=64) (n:=32) (m:=28) (z:=(-26401)) (w:=28986) p35771x2_3 p35771x3_4
private theorem p35771x0_4 : Sum (page 35771) 0 124 7499 := join (a:=0) (n:=64) (m:=60) (z:=4914) (w:=2585) p35771x0_2 p35771x2_4
private theorem r35771 : Mixed 35771 35772 := rect_one (certify (K:=220) (blocks:=124) (s:=(-1338)) (t:=7499) (by decide +kernel) s35771x0_2 p35771x0_4 (by decide +kernel))
private theorem g35771 : Mixed 35772 35797 := from_sparse (skip_interval (n:=25) (w:=0x4028081210038081a04018080a08058080604128080e400d808a604) (by decide +kernel))
private theorem s35797x0_1 : Sum (candidate 35797) 1 192 (-412) := checked (by decide +kernel)
private theorem s35797x1_2 : Sum (candidate 35797) 193 28 (-889) := checked (by decide +kernel)
private theorem s35797x0_2 : Sum (candidate 35797) 1 220 (-1301) := join (a:=1) (n:=192) (m:=28) (z:=(-412)) (w:=(-889)) s35797x0_1 s35797x1_2
private theorem p35797x0_1 : Sum (page 35797) 0 32 25755 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35797x1_2 : Sum (page 35797) 32 32 (-20719) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35797x0_2 : Sum (page 35797) 0 64 5036 := join (a:=0) (n:=32) (m:=32) (z:=25755) (w:=(-20719)) p35797x0_1 p35797x1_2
private theorem p35797x2_3 : Sum (page 35797) 64 32 (-26529) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35797x3_4 : Sum (page 35797) 96 28 28955 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35797x2_4 : Sum (page 35797) 64 60 2426 := join (a:=64) (n:=32) (m:=28) (z:=(-26529)) (w:=28955) p35797x2_3 p35797x3_4
private theorem p35797x0_4 : Sum (page 35797) 0 124 7462 := join (a:=0) (n:=64) (m:=60) (z:=5036) (w:=2426) p35797x0_2 p35797x2_4
private theorem r35797 : Mixed 35797 35798 := rect_one (certify (K:=220) (blocks:=124) (s:=(-1301)) (t:=7462) (by decide +kernel) s35797x0_2 p35797x0_4 (by decide +kernel))
private theorem g35797 : Mixed 35798 35801 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s35801x0_1 : Sum (candidate 35801) 1 192 (-445) := checked (by decide +kernel)
private theorem s35801x1_2 : Sum (candidate 35801) 193 27 (-918) := checked (by decide +kernel)
private theorem s35801x0_2 : Sum (candidate 35801) 1 219 (-1363) := join (a:=1) (n:=192) (m:=27) (z:=(-445)) (w:=(-918)) s35801x0_1 s35801x1_2
private theorem p35801x0_1 : Sum (page 35801) 0 32 25698 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35801x1_2 : Sum (page 35801) 32 32 (-20688) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35801x0_2 : Sum (page 35801) 0 64 5010 := join (a:=0) (n:=32) (m:=32) (z:=25698) (w:=(-20688)) p35801x0_1 p35801x1_2
private theorem p35801x2_3 : Sum (page 35801) 64 32 (-26484) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35801x3_4 : Sum (page 35801) 96 28 28970 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35801x2_4 : Sum (page 35801) 64 60 2486 := join (a:=64) (n:=32) (m:=28) (z:=(-26484)) (w:=28970) p35801x2_3 p35801x3_4
private theorem p35801x0_4 : Sum (page 35801) 0 124 7496 := join (a:=0) (n:=64) (m:=60) (z:=5010) (w:=2486) p35801x0_2 p35801x2_4
private theorem r35801 : Mixed 35801 35802 := rect_one (certify (K:=219) (blocks:=124) (s:=(-1363)) (t:=7496) (by decide +kernel) s35801x0_2 p35801x0_4 (by decide +kernel))
private theorem g35801 : Mixed 35802 35803 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s35803x0_1 : Sum (candidate 35803) 1 192 (-422) := checked (by decide +kernel)
private theorem s35803x1_2 : Sum (candidate 35803) 193 27 (-914) := checked (by decide +kernel)
private theorem s35803x0_2 : Sum (candidate 35803) 1 219 (-1336) := join (a:=1) (n:=192) (m:=27) (z:=(-422)) (w:=(-914)) s35803x0_1 s35803x1_2
private theorem p35803x0_1 : Sum (page 35803) 0 32 25672 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35803x1_2 : Sum (page 35803) 32 32 (-20690) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35803x0_2 : Sum (page 35803) 0 64 4982 := join (a:=0) (n:=32) (m:=32) (z:=25672) (w:=(-20690)) p35803x0_1 p35803x1_2
private theorem p35803x2_3 : Sum (page 35803) 64 32 (-26473) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35803x3_4 : Sum (page 35803) 96 28 28960 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35803x2_4 : Sum (page 35803) 64 60 2487 := join (a:=64) (n:=32) (m:=28) (z:=(-26473)) (w:=28960) p35803x2_3 p35803x3_4
private theorem p35803x0_4 : Sum (page 35803) 0 124 7469 := join (a:=0) (n:=64) (m:=60) (z:=4982) (w:=2487) p35803x0_2 p35803x2_4
private theorem r35803 : Mixed 35803 35804 := rect_one (certify (K:=219) (blocks:=124) (s:=(-1336)) (t:=7469) (by decide +kernel) s35803x0_2 p35803x0_4 (by decide +kernel))
private theorem g35803 : Mixed 35804 35809 := from_sparse (skip_interval (n:=5) (w:=0x201e8080604) (by decide +kernel))
private theorem s35809x0_1 : Sum (candidate 35809) 1 192 (-433) := checked (by decide +kernel)
private theorem s35809x1_2 : Sum (candidate 35809) 193 27 (-918) := checked (by decide +kernel)
private theorem s35809x0_2 : Sum (candidate 35809) 1 219 (-1351) := join (a:=1) (n:=192) (m:=27) (z:=(-433)) (w:=(-918)) s35809x0_1 s35809x1_2
private theorem p35809x0_1 : Sum (page 35809) 0 32 25734 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35809x1_2 : Sum (page 35809) 32 32 (-20730) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35809x0_2 : Sum (page 35809) 0 64 5004 := join (a:=0) (n:=32) (m:=32) (z:=25734) (w:=(-20730)) p35809x0_1 p35809x1_2
private theorem p35809x2_3 : Sum (page 35809) 64 32 (-26453) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35809x3_4 : Sum (page 35809) 96 28 28933 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35809x2_4 : Sum (page 35809) 64 60 2480 := join (a:=64) (n:=32) (m:=28) (z:=(-26453)) (w:=28933) p35809x2_3 p35809x3_4
private theorem p35809x0_4 : Sum (page 35809) 0 124 7484 := join (a:=0) (n:=64) (m:=60) (z:=5004) (w:=2480) p35809x0_2 p35809x2_4
private theorem r35809 : Mixed 35809 35810 := rect_one (certify (K:=219) (blocks:=124) (s:=(-1351)) (t:=7484) (by decide +kernel) s35809x0_2 p35809x0_4 (by decide +kernel))
private theorem g35809 : Mixed 35810 35831 := from_sparse (skip_interval (n:=21) (w:=0x20d81016020c8400602388106202018200a021d8101202) (by decide +kernel))
private theorem s35831x0_1 : Sum (candidate 35831) 1 192 (-453) := checked (by decide +kernel)
private theorem s35831x1_2 : Sum (candidate 35831) 193 27 (-903) := checked (by decide +kernel)
private theorem s35831x0_2 : Sum (candidate 35831) 1 219 (-1356) := join (a:=1) (n:=192) (m:=27) (z:=(-453)) (w:=(-903)) s35831x0_1 s35831x1_2
private theorem p35831x0_1 : Sum (page 35831) 0 32 25718 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35831x1_2 : Sum (page 35831) 32 32 (-20684) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35831x0_2 : Sum (page 35831) 0 64 5034 := join (a:=0) (n:=32) (m:=32) (z:=25718) (w:=(-20684)) p35831x0_1 p35831x1_2
private theorem p35831x2_3 : Sum (page 35831) 64 32 (-26451) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35831x3_4 : Sum (page 35831) 96 28 28906 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35831x2_4 : Sum (page 35831) 64 60 2455 := join (a:=64) (n:=32) (m:=28) (z:=(-26451)) (w:=28906) p35831x2_3 p35831x3_4
private theorem p35831x0_4 : Sum (page 35831) 0 124 7489 := join (a:=0) (n:=64) (m:=60) (z:=5034) (w:=2455) p35831x0_2 p35831x2_4
private theorem r35831 : Mixed 35831 35832 := rect_one (certify (K:=219) (blocks:=124) (s:=(-1356)) (t:=7489) (by decide +kernel) s35831x0_2 p35831x0_4 (by decide +kernel))
private theorem g35831 : Mixed 35832 35837 := from_sparse (skip_interval (n:=5) (w:=0x4018080e08) (by decide +kernel))
private theorem s35837x0_1 : Sum (candidate 35837) 1 192 (-480) := checked (by decide +kernel)
private theorem s35837x1_2 : Sum (candidate 35837) 193 27 (-886) := checked (by decide +kernel)
private theorem s35837x0_2 : Sum (candidate 35837) 1 219 (-1366) := join (a:=1) (n:=192) (m:=27) (z:=(-480)) (w:=(-886)) s35837x0_1 s35837x1_2
private theorem p35837x0_1 : Sum (page 35837) 0 32 25692 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35837x1_2 : Sum (page 35837) 32 32 (-20724) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35837x0_2 : Sum (page 35837) 0 64 4968 := join (a:=0) (n:=32) (m:=32) (z:=25692) (w:=(-20724)) p35837x0_1 p35837x1_2
private theorem p35837x2_3 : Sum (page 35837) 64 32 (-26411) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35837x3_4 : Sum (page 35837) 96 28 28942 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35837x2_4 : Sum (page 35837) 64 60 2531 := join (a:=64) (n:=32) (m:=28) (z:=(-26411)) (w:=28942) p35837x2_3 p35837x3_4
private theorem p35837x0_4 : Sum (page 35837) 0 124 7499 := join (a:=0) (n:=64) (m:=60) (z:=4968) (w:=2531) p35837x0_2 p35837x2_4
private theorem r35837 : Mixed 35837 35838 := rect_one (certify (K:=219) (blocks:=124) (s:=(-1366)) (t:=7499) (by decide +kernel) s35837x0_2 p35837x0_4 (by decide +kernel))
private theorem g35837 : Mixed 35838 35839 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s35839x0_1 : Sum (candidate 35839) 1 192 (-481) := checked (by decide +kernel)
private theorem s35839x1_2 : Sum (candidate 35839) 193 27 (-897) := checked (by decide +kernel)
private theorem s35839x0_2 : Sum (candidate 35839) 1 219 (-1378) := join (a:=1) (n:=192) (m:=27) (z:=(-481)) (w:=(-897)) s35839x0_1 s35839x1_2
private theorem p35839x0_1 : Sum (page 35839) 0 32 25740 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35839x1_2 : Sum (page 35839) 32 32 (-20740) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35839x0_2 : Sum (page 35839) 0 64 5000 := join (a:=0) (n:=32) (m:=32) (z:=25740) (w:=(-20740)) p35839x0_1 p35839x1_2
private theorem p35839x2_3 : Sum (page 35839) 64 32 (-26409) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35839x3_4 : Sum (page 35839) 96 28 28920 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35839x2_4 : Sum (page 35839) 64 60 2511 := join (a:=64) (n:=32) (m:=28) (z:=(-26409)) (w:=28920) p35839x2_3 p35839x3_4
private theorem p35839x0_4 : Sum (page 35839) 0 124 7511 := join (a:=0) (n:=64) (m:=60) (z:=5000) (w:=2511) p35839x0_2 p35839x2_4
private theorem r35839 : Mixed 35839 35840 := rect_one (certify (K:=219) (blocks:=124) (s:=(-1378)) (t:=7511) (by decide +kernel) s35839x0_2 p35839x0_4 (by decide +kernel))
private theorem g35839 : Mixed 35840 35851 := from_sparse (skip_interval (n:=11) (w:=0x81608048080a04248080623) (by decide +kernel))
private theorem s35851x0_1 : Sum (candidate 35851) 1 192 (-401) := checked (by decide +kernel)
private theorem s35851x1_2 : Sum (candidate 35851) 193 27 (-859) := checked (by decide +kernel)
private theorem s35851x0_2 : Sum (candidate 35851) 1 219 (-1260) := join (a:=1) (n:=192) (m:=27) (z:=(-401)) (w:=(-859)) s35851x0_1 s35851x1_2
private theorem p35851x0_1 : Sum (page 35851) 0 32 25596 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35851x1_2 : Sum (page 35851) 32 32 (-20647) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35851x0_2 : Sum (page 35851) 0 64 4949 := join (a:=0) (n:=32) (m:=32) (z:=25596) (w:=(-20647)) p35851x0_1 p35851x1_2
private theorem p35851x2_3 : Sum (page 35851) 64 32 (-26435) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35851x3_4 : Sum (page 35851) 96 28 28879 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35851x2_4 : Sum (page 35851) 64 60 2444 := join (a:=64) (n:=32) (m:=28) (z:=(-26435)) (w:=28879) p35851x2_3 p35851x3_4
private theorem p35851x0_4 : Sum (page 35851) 0 124 7393 := join (a:=0) (n:=64) (m:=60) (z:=4949) (w:=2444) p35851x0_2 p35851x2_4
private theorem r35851 : Mixed 35851 35852 := rect_one (certify (K:=219) (blocks:=124) (s:=(-1260)) (t:=7393) (by decide +kernel) s35851x0_2 p35851x0_4 (by decide +kernel))
private theorem g35851 : Mixed 35852 35863 := from_sparse (skip_interval (n:=11) (w:=0x80e04018082e10028080604) (by decide +kernel))
private theorem s35863x0_1 : Sum (candidate 35863) 1 192 (-473) := checked (by decide +kernel)
private theorem s35863x1_2 : Sum (candidate 35863) 193 27 (-861) := checked (by decide +kernel)
private theorem s35863x0_2 : Sum (candidate 35863) 1 219 (-1334) := join (a:=1) (n:=192) (m:=27) (z:=(-473)) (w:=(-861)) s35863x0_1 s35863x1_2
private theorem p35863x0_1 : Sum (page 35863) 0 32 25678 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35863x1_2 : Sum (page 35863) 32 32 (-20739) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35863x0_2 : Sum (page 35863) 0 64 4939 := join (a:=0) (n:=32) (m:=32) (z:=25678) (w:=(-20739)) p35863x0_1 p35863x1_2
private theorem p35863x2_3 : Sum (page 35863) 64 32 (-26392) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35863x3_4 : Sum (page 35863) 96 28 28920 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p35863x2_4 : Sum (page 35863) 64 60 2528 := join (a:=64) (n:=32) (m:=28) (z:=(-26392)) (w:=28920) p35863x2_3 p35863x3_4
private theorem p35863x0_4 : Sum (page 35863) 0 124 7467 := join (a:=0) (n:=64) (m:=60) (z:=4939) (w:=2528) p35863x0_2 p35863x2_4
private theorem r35863 : Mixed 35863 35864 := rect_one (certify (K:=219) (blocks:=124) (s:=(-1334)) (t:=7467) (by decide +kernel) s35863x0_2 p35863x0_4 (by decide +kernel))
private theorem g35863 : Mixed 35864 35869 := from_sparse (skip_interval (n:=5) (w:=0x4068081208) (by decide +kernel))
private theorem h0_1 : Mixed 35323 35324 := r35323
private theorem h1_2 : Mixed 35324 35327 := g35323
private theorem h2_3 : Mixed 35327 35328 := r35327
private theorem h1_3 : Mixed 35324 35328 := mixed_join (b:=35327) h1_2 h2_3
private theorem h0_3 : Mixed 35323 35328 := mixed_join (b:=35324) h0_1 h1_3
private theorem h3_4 : Mixed 35328 35339 := g35327
private theorem h4_5 : Mixed 35339 35340 := r35339
private theorem h5_6 : Mixed 35340 35353 := g35339
private theorem h4_6 : Mixed 35339 35353 := mixed_join (b:=35340) h4_5 h5_6
private theorem h3_6 : Mixed 35328 35353 := mixed_join (b:=35339) h3_4 h4_6
private theorem h0_6 : Mixed 35323 35353 := mixed_join (b:=35328) h0_3 h3_6
private theorem h6_7 : Mixed 35353 35354 := r35353
private theorem h7_8 : Mixed 35354 35363 := g35353
private theorem h8_9 : Mixed 35363 35364 := r35363
private theorem h7_9 : Mixed 35354 35364 := mixed_join (b:=35363) h7_8 h8_9
private theorem h6_9 : Mixed 35353 35364 := mixed_join (b:=35354) h6_7 h7_9
private theorem h9_10 : Mixed 35364 35381 := g35363
private theorem h10_11 : Mixed 35381 35382 := r35381
private theorem h11_12 : Mixed 35382 35393 := g35381
private theorem h10_12 : Mixed 35381 35393 := mixed_join (b:=35382) h10_11 h11_12
private theorem h9_12 : Mixed 35364 35393 := mixed_join (b:=35381) h9_10 h10_12
private theorem h6_12 : Mixed 35353 35393 := mixed_join (b:=35364) h6_9 h9_12
private theorem h0_12 : Mixed 35323 35393 := mixed_join (b:=35353) h0_6 h6_12
private theorem h12_13 : Mixed 35393 35394 := r35393
private theorem h13_14 : Mixed 35394 35401 := g35393
private theorem h14_15 : Mixed 35401 35402 := r35401
private theorem h13_15 : Mixed 35394 35402 := mixed_join (b:=35401) h13_14 h14_15
private theorem h12_15 : Mixed 35393 35402 := mixed_join (b:=35394) h12_13 h13_15
private theorem h15_16 : Mixed 35402 35407 := g35401
private theorem h16_17 : Mixed 35407 35408 := r35407
private theorem h17_18 : Mixed 35408 35419 := g35407
private theorem h16_18 : Mixed 35407 35419 := mixed_join (b:=35408) h16_17 h17_18
private theorem h15_18 : Mixed 35402 35419 := mixed_join (b:=35407) h15_16 h16_18
private theorem h12_18 : Mixed 35393 35419 := mixed_join (b:=35402) h12_15 h15_18
private theorem h18_19 : Mixed 35419 35420 := r35419
private theorem h19_20 : Mixed 35420 35423 := g35419
private theorem h20_21 : Mixed 35423 35424 := r35423
private theorem h19_21 : Mixed 35420 35424 := mixed_join (b:=35423) h19_20 h20_21
private theorem h18_21 : Mixed 35419 35424 := mixed_join (b:=35420) h18_19 h19_21
private theorem h21_22 : Mixed 35424 35437 := g35423
private theorem h22_23 : Mixed 35437 35438 := r35437
private theorem h23_24 : Mixed 35438 35447 := g35437
private theorem h22_24 : Mixed 35437 35447 := mixed_join (b:=35438) h22_23 h23_24
private theorem h21_24 : Mixed 35424 35447 := mixed_join (b:=35437) h21_22 h22_24
private theorem h18_24 : Mixed 35419 35447 := mixed_join (b:=35424) h18_21 h21_24
private theorem h12_24 : Mixed 35393 35447 := mixed_join (b:=35419) h12_18 h18_24
private theorem h0_24 : Mixed 35323 35447 := mixed_join (b:=35393) h0_12 h12_24
private theorem h24_25 : Mixed 35447 35448 := r35447
private theorem h25_26 : Mixed 35448 35449 := g35447
private theorem h26_27 : Mixed 35449 35450 := r35449
private theorem h25_27 : Mixed 35448 35450 := mixed_join (b:=35449) h25_26 h26_27
private theorem h24_27 : Mixed 35447 35450 := mixed_join (b:=35448) h24_25 h25_27
private theorem h27_28 : Mixed 35450 35461 := g35449
private theorem h28_29 : Mixed 35461 35462 := r35461
private theorem h29_30 : Mixed 35462 35491 := g35461
private theorem h28_30 : Mixed 35461 35491 := mixed_join (b:=35462) h28_29 h29_30
private theorem h27_30 : Mixed 35450 35491 := mixed_join (b:=35461) h27_28 h28_30
private theorem h24_30 : Mixed 35447 35491 := mixed_join (b:=35450) h24_27 h27_30
private theorem h30_31 : Mixed 35491 35492 := r35491
private theorem h31_32 : Mixed 35492 35507 := g35491
private theorem h32_33 : Mixed 35507 35508 := r35507
private theorem h31_33 : Mixed 35492 35508 := mixed_join (b:=35507) h31_32 h32_33
private theorem h30_33 : Mixed 35491 35508 := mixed_join (b:=35492) h30_31 h31_33
private theorem h33_34 : Mixed 35508 35509 := g35507
private theorem h34_35 : Mixed 35509 35510 := r35509
private theorem h35_36 : Mixed 35510 35521 := g35509
private theorem h34_36 : Mixed 35509 35521 := mixed_join (b:=35510) h34_35 h35_36
private theorem h33_36 : Mixed 35508 35521 := mixed_join (b:=35509) h33_34 h34_36
private theorem h30_36 : Mixed 35491 35521 := mixed_join (b:=35508) h30_33 h33_36
private theorem h24_36 : Mixed 35447 35521 := mixed_join (b:=35491) h24_30 h30_36
private theorem h36_37 : Mixed 35521 35522 := r35521
private theorem h37_38 : Mixed 35522 35527 := g35521
private theorem h38_39 : Mixed 35527 35528 := r35527
private theorem h37_39 : Mixed 35522 35528 := mixed_join (b:=35527) h37_38 h38_39
private theorem h36_39 : Mixed 35521 35528 := mixed_join (b:=35522) h36_37 h37_39
private theorem h39_40 : Mixed 35528 35531 := g35527
private theorem h40_41 : Mixed 35531 35532 := r35531
private theorem h41_42 : Mixed 35532 35533 := g35531
private theorem h40_42 : Mixed 35531 35533 := mixed_join (b:=35532) h40_41 h41_42
private theorem h39_42 : Mixed 35528 35533 := mixed_join (b:=35531) h39_40 h40_42
private theorem h36_42 : Mixed 35521 35533 := mixed_join (b:=35528) h36_39 h39_42
private theorem h42_43 : Mixed 35533 35534 := r35533
private theorem h43_44 : Mixed 35534 35537 := g35533
private theorem h44_45 : Mixed 35537 35538 := r35537
private theorem h43_45 : Mixed 35534 35538 := mixed_join (b:=35537) h43_44 h44_45
private theorem h42_45 : Mixed 35533 35538 := mixed_join (b:=35534) h42_43 h43_45
private theorem h45_46 : Mixed 35538 35543 := g35537
private theorem h46_47 : Mixed 35543 35544 := r35543
private theorem h47_48 : Mixed 35544 35569 := g35543
private theorem h46_48 : Mixed 35543 35569 := mixed_join (b:=35544) h46_47 h47_48
private theorem h45_48 : Mixed 35538 35569 := mixed_join (b:=35543) h45_46 h46_48
private theorem h42_48 : Mixed 35533 35569 := mixed_join (b:=35538) h42_45 h45_48
private theorem h36_48 : Mixed 35521 35569 := mixed_join (b:=35533) h36_42 h42_48
private theorem h24_48 : Mixed 35447 35569 := mixed_join (b:=35521) h24_36 h36_48
private theorem h0_48 : Mixed 35323 35569 := mixed_join (b:=35447) h0_24 h24_48
private theorem h48_49 : Mixed 35569 35570 := r35569
private theorem h49_50 : Mixed 35570 35573 := g35569
private theorem h50_51 : Mixed 35573 35574 := r35573
private theorem h49_51 : Mixed 35570 35574 := mixed_join (b:=35573) h49_50 h50_51
private theorem h48_51 : Mixed 35569 35574 := mixed_join (b:=35570) h48_49 h49_51
private theorem h51_52 : Mixed 35574 35591 := g35573
private theorem h52_53 : Mixed 35591 35592 := r35591
private theorem h53_54 : Mixed 35592 35593 := g35591
private theorem h52_54 : Mixed 35591 35593 := mixed_join (b:=35592) h52_53 h53_54
private theorem h51_54 : Mixed 35574 35593 := mixed_join (b:=35591) h51_52 h52_54
private theorem h48_54 : Mixed 35569 35593 := mixed_join (b:=35574) h48_51 h51_54
private theorem h54_55 : Mixed 35593 35594 := r35593
private theorem h55_56 : Mixed 35594 35597 := g35593
private theorem h56_57 : Mixed 35597 35598 := r35597
private theorem h55_57 : Mixed 35594 35598 := mixed_join (b:=35597) h55_56 h56_57
private theorem h54_57 : Mixed 35593 35598 := mixed_join (b:=35594) h54_55 h55_57
private theorem h57_58 : Mixed 35598 35603 := g35597
private theorem h58_59 : Mixed 35603 35604 := r35603
private theorem h59_60 : Mixed 35604 35617 := g35603
private theorem h58_60 : Mixed 35603 35617 := mixed_join (b:=35604) h58_59 h59_60
private theorem h57_60 : Mixed 35598 35617 := mixed_join (b:=35603) h57_58 h58_60
private theorem h54_60 : Mixed 35593 35617 := mixed_join (b:=35598) h54_57 h57_60
private theorem h48_60 : Mixed 35569 35617 := mixed_join (b:=35593) h48_54 h54_60
private theorem h60_61 : Mixed 35617 35618 := r35617
private theorem h61_62 : Mixed 35618 35671 := g35617
private theorem h62_63 : Mixed 35671 35672 := r35671
private theorem h61_63 : Mixed 35618 35672 := mixed_join (b:=35671) h61_62 h62_63
private theorem h60_63 : Mixed 35617 35672 := mixed_join (b:=35618) h60_61 h61_63
private theorem h63_64 : Mixed 35672 35677 := g35671
private theorem h64_65 : Mixed 35677 35678 := r35677
private theorem h65_66 : Mixed 35678 35729 := g35677
private theorem h64_66 : Mixed 35677 35729 := mixed_join (b:=35678) h64_65 h65_66
private theorem h63_66 : Mixed 35672 35729 := mixed_join (b:=35677) h63_64 h64_66
private theorem h60_66 : Mixed 35617 35729 := mixed_join (b:=35672) h60_63 h63_66
private theorem h66_67 : Mixed 35729 35730 := r35729
private theorem h67_68 : Mixed 35730 35731 := g35729
private theorem h68_69 : Mixed 35731 35732 := r35731
private theorem h67_69 : Mixed 35730 35732 := mixed_join (b:=35731) h67_68 h68_69
private theorem h66_69 : Mixed 35729 35732 := mixed_join (b:=35730) h66_67 h67_69
private theorem h69_70 : Mixed 35732 35747 := g35731
private theorem h70_71 : Mixed 35747 35748 := r35747
private theorem h71_72 : Mixed 35748 35753 := g35747
private theorem h70_72 : Mixed 35747 35753 := mixed_join (b:=35748) h70_71 h71_72
private theorem h69_72 : Mixed 35732 35753 := mixed_join (b:=35747) h69_70 h70_72
private theorem h66_72 : Mixed 35729 35753 := mixed_join (b:=35732) h66_69 h69_72
private theorem h60_72 : Mixed 35617 35753 := mixed_join (b:=35729) h60_66 h66_72
private theorem h48_72 : Mixed 35569 35753 := mixed_join (b:=35617) h48_60 h60_72
private theorem h72_73 : Mixed 35753 35754 := r35753
private theorem h73_74 : Mixed 35754 35759 := g35753
private theorem h74_75 : Mixed 35759 35760 := r35759
private theorem h73_75 : Mixed 35754 35760 := mixed_join (b:=35759) h73_74 h74_75
private theorem h72_75 : Mixed 35753 35760 := mixed_join (b:=35754) h72_73 h73_75
private theorem h75_76 : Mixed 35760 35771 := g35759
private theorem h76_77 : Mixed 35771 35772 := r35771
private theorem h77_78 : Mixed 35772 35797 := g35771
private theorem h76_78 : Mixed 35771 35797 := mixed_join (b:=35772) h76_77 h77_78
private theorem h75_78 : Mixed 35760 35797 := mixed_join (b:=35771) h75_76 h76_78
private theorem h72_78 : Mixed 35753 35797 := mixed_join (b:=35760) h72_75 h75_78
private theorem h78_79 : Mixed 35797 35798 := r35797
private theorem h79_80 : Mixed 35798 35801 := g35797
private theorem h80_81 : Mixed 35801 35802 := r35801
private theorem h79_81 : Mixed 35798 35802 := mixed_join (b:=35801) h79_80 h80_81
private theorem h78_81 : Mixed 35797 35802 := mixed_join (b:=35798) h78_79 h79_81
private theorem h81_82 : Mixed 35802 35803 := g35801
private theorem h82_83 : Mixed 35803 35804 := r35803
private theorem h83_84 : Mixed 35804 35809 := g35803
private theorem h82_84 : Mixed 35803 35809 := mixed_join (b:=35804) h82_83 h83_84
private theorem h81_84 : Mixed 35802 35809 := mixed_join (b:=35803) h81_82 h82_84
private theorem h78_84 : Mixed 35797 35809 := mixed_join (b:=35802) h78_81 h81_84
private theorem h72_84 : Mixed 35753 35809 := mixed_join (b:=35797) h72_78 h78_84
private theorem h84_85 : Mixed 35809 35810 := r35809
private theorem h85_86 : Mixed 35810 35831 := g35809
private theorem h86_87 : Mixed 35831 35832 := r35831
private theorem h85_87 : Mixed 35810 35832 := mixed_join (b:=35831) h85_86 h86_87
private theorem h84_87 : Mixed 35809 35832 := mixed_join (b:=35810) h84_85 h85_87
private theorem h87_88 : Mixed 35832 35837 := g35831
private theorem h88_89 : Mixed 35837 35838 := r35837
private theorem h89_90 : Mixed 35838 35839 := g35837
private theorem h88_90 : Mixed 35837 35839 := mixed_join (b:=35838) h88_89 h89_90
private theorem h87_90 : Mixed 35832 35839 := mixed_join (b:=35837) h87_88 h88_90
private theorem h84_90 : Mixed 35809 35839 := mixed_join (b:=35832) h84_87 h87_90
private theorem h90_91 : Mixed 35839 35840 := r35839
private theorem h91_92 : Mixed 35840 35851 := g35839
private theorem h92_93 : Mixed 35851 35852 := r35851
private theorem h91_93 : Mixed 35840 35852 := mixed_join (b:=35851) h91_92 h92_93
private theorem h90_93 : Mixed 35839 35852 := mixed_join (b:=35840) h90_91 h91_93
private theorem h93_94 : Mixed 35852 35863 := g35851
private theorem h94_95 : Mixed 35863 35864 := r35863
private theorem h95_96 : Mixed 35864 35869 := g35863
private theorem h94_96 : Mixed 35863 35869 := mixed_join (b:=35864) h94_95 h95_96
private theorem h93_96 : Mixed 35852 35869 := mixed_join (b:=35863) h93_94 h94_96
private theorem h90_96 : Mixed 35839 35869 := mixed_join (b:=35852) h90_93 h93_96
private theorem h84_96 : Mixed 35809 35869 := mixed_join (b:=35839) h84_90 h90_96
private theorem h72_96 : Mixed 35753 35869 := mixed_join (b:=35809) h72_84 h84_96
private theorem h48_96 : Mixed 35569 35869 := mixed_join (b:=35753) h48_72 h72_96
private theorem h0_96 : Mixed 35323 35869 := mixed_join (b:=35569) h0_48 h48_96
public theorem rows : Mixed 35323 35869 := h0_96
end ButheNumeric.Rect.RectGroup080
