module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup099
private theorem s44953x0_1 : Sum (candidate 44953) 1 192 80 := checked (by decide +kernel)
private theorem s44953x1_2 : Sum (candidate 44953) 193 3 259 := checked (by decide +kernel)
private theorem s44953x0_2 : Sum (candidate 44953) 1 195 339 := join (a:=1) (n:=192) (m:=3) (z:=80) (w:=259) s44953x0_1 s44953x1_2
private theorem p44953x0_1 : Sum (page 44953) 0 32 20479 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44953x1_2 : Sum (page 44953) 32 32 (-16531) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44953x0_2 : Sum (page 44953) 0 64 3948 := join (a:=0) (n:=32) (m:=32) (z:=20479) (w:=(-16531)) p44953x0_1 p44953x1_2
private theorem p44953x2_3 : Sum (page 44953) 64 32 (-21010) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44953x3_4 : Sum (page 44953) 96 15 31349 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44953x2_4 : Sum (page 44953) 64 47 10339 := join (a:=64) (n:=32) (m:=15) (z:=(-21010)) (w:=31349) p44953x2_3 p44953x3_4
private theorem p44953x0_4 : Sum (page 44953) 0 111 14287 := join (a:=0) (n:=64) (m:=47) (z:=3948) (w:=10339) p44953x0_2 p44953x2_4
private theorem r44953 : Mixed 44953 44954 := rect_one (certify (K:=195) (blocks:=111) (s:=339) (t:=14287) (by decide +kernel) s44953x0_2 p44953x0_4 (by decide +kernel))
private theorem g44953 : Mixed 44954 44959 := from_sparse (skip_interval (n:=5) (w:=0x2058117202) (by decide +kernel))
private theorem s44959x0_1 : Sum (candidate 44959) 1 192 104 := checked (by decide +kernel)
private theorem s44959x1_2 : Sum (candidate 44959) 193 3 263 := checked (by decide +kernel)
private theorem s44959x0_2 : Sum (candidate 44959) 1 195 367 := join (a:=1) (n:=192) (m:=3) (z:=104) (w:=263) s44959x0_1 s44959x1_2
private theorem p44959x0_1 : Sum (page 44959) 0 32 20507 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44959x1_2 : Sum (page 44959) 32 32 (-16564) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44959x0_2 : Sum (page 44959) 0 64 3943 := join (a:=0) (n:=32) (m:=32) (z:=20507) (w:=(-16564)) p44959x0_1 p44959x1_2
private theorem p44959x2_3 : Sum (page 44959) 64 32 (-21019) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44959x3_4 : Sum (page 44959) 96 15 31335 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44959x2_4 : Sum (page 44959) 64 47 10316 := join (a:=64) (n:=32) (m:=15) (z:=(-21019)) (w:=31335) p44959x2_3 p44959x3_4
private theorem p44959x0_4 : Sum (page 44959) 0 111 14259 := join (a:=0) (n:=64) (m:=47) (z:=3943) (w:=10316) p44959x0_2 p44959x2_4
private theorem r44959 : Mixed 44959 44960 := rect_one (certify (K:=195) (blocks:=111) (s:=367) (t:=14259) (by decide +kernel) s44959x0_2 p44959x0_4 (by decide +kernel))
private theorem g44959 : Mixed 44960 44963 := from_sparse (skip_interval (n:=3) (w:=0x80620) (by decide +kernel))
private theorem s44963x0_1 : Sum (candidate 44963) 1 192 149 := checked (by decide +kernel)
private theorem s44963x1_2 : Sum (candidate 44963) 193 3 268 := checked (by decide +kernel)
private theorem s44963x0_2 : Sum (candidate 44963) 1 195 417 := join (a:=1) (n:=192) (m:=3) (z:=149) (w:=268) s44963x0_1 s44963x1_2
private theorem p44963x0_1 : Sum (page 44963) 0 32 20485 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44963x1_2 : Sum (page 44963) 32 32 (-16546) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44963x0_2 : Sum (page 44963) 0 64 3939 := join (a:=0) (n:=32) (m:=32) (z:=20485) (w:=(-16546)) p44963x0_1 p44963x1_2
private theorem p44963x2_3 : Sum (page 44963) 64 32 (-21076) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44963x3_4 : Sum (page 44963) 96 15 31346 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44963x2_4 : Sum (page 44963) 64 47 10270 := join (a:=64) (n:=32) (m:=15) (z:=(-21076)) (w:=31346) p44963x2_3 p44963x3_4
private theorem p44963x0_4 : Sum (page 44963) 0 111 14209 := join (a:=0) (n:=64) (m:=47) (z:=3939) (w:=10270) p44963x0_2 p44963x2_4
private theorem r44963 : Mixed 44963 44964 := rect_one (certify (K:=195) (blocks:=111) (s:=417) (t:=14209) (by decide +kernel) s44963x0_2 p44963x0_4 (by decide +kernel))
private theorem g44963 : Mixed 44964 44971 := from_sparse (skip_interval (n:=7) (w:=0x98208018080a04) (by decide +kernel))
private theorem s44971x0_1 : Sum (candidate 44971) 1 192 159 := checked (by decide +kernel)
private theorem s44971x1_2 : Sum (candidate 44971) 193 3 280 := checked (by decide +kernel)
private theorem s44971x0_2 : Sum (candidate 44971) 1 195 439 := join (a:=1) (n:=192) (m:=3) (z:=159) (w:=280) s44971x0_1 s44971x1_2
private theorem p44971x0_1 : Sum (page 44971) 0 32 20406 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44971x1_2 : Sum (page 44971) 32 32 (-16496) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44971x0_2 : Sum (page 44971) 0 64 3910 := join (a:=0) (n:=32) (m:=32) (z:=20406) (w:=(-16496)) p44971x0_1 p44971x1_2
private theorem p44971x2_3 : Sum (page 44971) 64 32 (-21031) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44971x3_4 : Sum (page 44971) 96 15 31308 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44971x2_4 : Sum (page 44971) 64 47 10277 := join (a:=64) (n:=32) (m:=15) (z:=(-21031)) (w:=31308) p44971x2_3 p44971x3_4
private theorem p44971x0_4 : Sum (page 44971) 0 111 14187 := join (a:=0) (n:=64) (m:=47) (z:=3910) (w:=10277) p44971x0_2 p44971x2_4
private theorem r44971 : Mixed 44971 44972 := rect_one (certify (K:=195) (blocks:=111) (s:=439) (t:=14187) (by decide +kernel) s44971x0_2 p44971x0_4 (by decide +kernel))
private theorem g44971 : Mixed 44972 44983 := from_sparse (skip_interval (n:=11) (w:=0x83e040180852100c8081204) (by decide +kernel))
private theorem s44983x0_1 : Sum (candidate 44983) 1 192 106 := checked (by decide +kernel)
private theorem s44983x1_2 : Sum (candidate 44983) 193 3 271 := checked (by decide +kernel)
private theorem s44983x0_2 : Sum (candidate 44983) 1 195 377 := join (a:=1) (n:=192) (m:=3) (z:=106) (w:=271) s44983x0_1 s44983x1_2
private theorem p44983x0_1 : Sum (page 44983) 0 32 20473 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44983x1_2 : Sum (page 44983) 32 32 (-16508) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44983x0_2 : Sum (page 44983) 0 64 3965 := join (a:=0) (n:=32) (m:=32) (z:=20473) (w:=(-16508)) p44983x0_1 p44983x1_2
private theorem p44983x2_3 : Sum (page 44983) 64 32 (-21012) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44983x3_4 : Sum (page 44983) 96 15 31296 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44983x2_4 : Sum (page 44983) 64 47 10284 := join (a:=64) (n:=32) (m:=15) (z:=(-21012)) (w:=31296) p44983x2_3 p44983x3_4
private theorem p44983x0_4 : Sum (page 44983) 0 111 14249 := join (a:=0) (n:=64) (m:=47) (z:=3965) (w:=10284) p44983x0_2 p44983x2_4
private theorem r44983 : Mixed 44983 44984 := rect_one (certify (K:=195) (blocks:=111) (s:=377) (t:=14249) (by decide +kernel) s44983x0_2 p44983x0_4 (by decide +kernel))
private theorem g44983 : Mixed 44984 44987 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s44987x0_1 : Sum (candidate 44987) 1 192 85 := checked (by decide +kernel)
private theorem s44987x1_2 : Sum (candidate 44987) 193 3 266 := checked (by decide +kernel)
private theorem s44987x0_2 : Sum (candidate 44987) 1 195 351 := join (a:=1) (n:=192) (m:=3) (z:=85) (w:=266) s44987x0_1 s44987x1_2
private theorem p44987x0_1 : Sum (page 44987) 0 32 20520 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44987x1_2 : Sum (page 44987) 32 32 (-16514) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44987x0_2 : Sum (page 44987) 0 64 4006 := join (a:=0) (n:=32) (m:=32) (z:=20520) (w:=(-16514)) p44987x0_1 p44987x1_2
private theorem p44987x2_3 : Sum (page 44987) 64 32 (-21032) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44987x3_4 : Sum (page 44987) 96 15 31301 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p44987x2_4 : Sum (page 44987) 64 47 10269 := join (a:=64) (n:=32) (m:=15) (z:=(-21032)) (w:=31301) p44987x2_3 p44987x3_4
private theorem p44987x0_4 : Sum (page 44987) 0 111 14275 := join (a:=0) (n:=64) (m:=47) (z:=4006) (w:=10269) p44987x0_2 p44987x2_4
private theorem r44987 : Mixed 44987 44988 := rect_one (certify (K:=195) (blocks:=111) (s:=351) (t:=14275) (by decide +kernel) s44987x0_2 p44987x0_4 (by decide +kernel))
private theorem g44987 : Mixed 44988 45007 := from_sparse (skip_interval (n:=19) (w:=0x80a04018081608088080604028081a40048080e04) (by decide +kernel))
private theorem s45007x0_1 : Sum (candidate 45007) 1 192 140 := checked (by decide +kernel)
private theorem s45007x1_2 : Sum (candidate 45007) 193 3 264 := checked (by decide +kernel)
private theorem s45007x0_2 : Sum (candidate 45007) 1 195 404 := join (a:=1) (n:=192) (m:=3) (z:=140) (w:=264) s45007x0_1 s45007x1_2
private theorem p45007x0_1 : Sum (page 45007) 0 32 20418 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45007x1_2 : Sum (page 45007) 32 32 (-16462) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45007x0_2 : Sum (page 45007) 0 64 3956 := join (a:=0) (n:=32) (m:=32) (z:=20418) (w:=(-16462)) p45007x0_1 p45007x1_2
private theorem p45007x2_3 : Sum (page 45007) 64 32 (-21051) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45007x3_4 : Sum (page 45007) 96 15 31317 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45007x2_4 : Sum (page 45007) 64 47 10266 := join (a:=64) (n:=32) (m:=15) (z:=(-21051)) (w:=31317) p45007x2_3 p45007x3_4
private theorem p45007x0_4 : Sum (page 45007) 0 111 14222 := join (a:=0) (n:=64) (m:=47) (z:=3956) (w:=10266) p45007x0_2 p45007x2_4
private theorem r45007 : Mixed 45007 45008 := rect_one (certify (K:=195) (blocks:=111) (s:=404) (t:=14222) (by decide +kernel) s45007x0_2 p45007x0_4 (by decide +kernel))
private theorem g45007 : Mixed 45008 45013 := from_sparse (skip_interval (n:=5) (w:=0x4098083610) (by decide +kernel))
private theorem s45013x0_1 : Sum (candidate 45013) 1 192 118 := checked (by decide +kernel)
private theorem s45013x1_2 : Sum (candidate 45013) 193 3 266 := checked (by decide +kernel)
private theorem s45013x0_2 : Sum (candidate 45013) 1 195 384 := join (a:=1) (n:=192) (m:=3) (z:=118) (w:=266) s45013x0_1 s45013x1_2
private theorem p45013x0_1 : Sum (page 45013) 0 32 20483 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45013x1_2 : Sum (page 45013) 32 32 (-16510) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45013x0_2 : Sum (page 45013) 0 64 3973 := join (a:=0) (n:=32) (m:=32) (z:=20483) (w:=(-16510)) p45013x0_1 p45013x1_2
private theorem p45013x2_3 : Sum (page 45013) 64 32 (-21027) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45013x3_4 : Sum (page 45013) 96 15 31296 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45013x2_4 : Sum (page 45013) 64 47 10269 := join (a:=64) (n:=32) (m:=15) (z:=(-21027)) (w:=31296) p45013x2_3 p45013x3_4
private theorem p45013x0_4 : Sum (page 45013) 0 111 14242 := join (a:=0) (n:=64) (m:=47) (z:=3973) (w:=10269) p45013x0_2 p45013x2_4
private theorem r45013 : Mixed 45013 45014 := rect_one (certify (K:=195) (blocks:=111) (s:=384) (t:=14242) (by decide +kernel) s45013x0_2 p45013x0_4 (by decide +kernel))
private theorem g45013 : Mixed 45014 45053 := from_sparse (skip_interval (n:=39) (w:=0x10060209820d602048103e022484006020e8100a020182062021281012020c8801602018101a02038200602) (by decide +kernel))
private theorem s45053x0_1 : Sum (candidate 45053) 1 192 96 := checked (by decide +kernel)
private theorem s45053x1_2 : Sum (candidate 45053) 193 3 256 := checked (by decide +kernel)
private theorem s45053x0_2 : Sum (candidate 45053) 1 195 352 := join (a:=1) (n:=192) (m:=3) (z:=96) (w:=256) s45053x0_1 s45053x1_2
private theorem p45053x0_1 : Sum (page 45053) 0 32 20464 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45053x1_2 : Sum (page 45053) 32 32 (-16475) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45053x0_2 : Sum (page 45053) 0 64 3989 := join (a:=0) (n:=32) (m:=32) (z:=20464) (w:=(-16475)) p45053x0_1 p45053x1_2
private theorem p45053x2_3 : Sum (page 45053) 64 32 (-21050) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45053x3_4 : Sum (page 45053) 96 15 31335 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45053x2_4 : Sum (page 45053) 64 47 10285 := join (a:=64) (n:=32) (m:=15) (z:=(-21050)) (w:=31335) p45053x2_3 p45053x3_4
private theorem p45053x0_4 : Sum (page 45053) 0 111 14274 := join (a:=0) (n:=64) (m:=47) (z:=3989) (w:=10285) p45053x0_2 p45053x2_4
private theorem r45053 : Mixed 45053 45054 := rect_one (certify (K:=195) (blocks:=111) (s:=352) (t:=14274) (by decide +kernel) s45053x0_2 p45053x0_4 (by decide +kernel))
private theorem g45053 : Mixed 45054 45061 := from_sparse (skip_interval (n:=7) (w:=0x100e020182c0a02) (by decide +kernel))
private theorem s45061x0_1 : Sum (candidate 45061) 1 192 124 := checked (by decide +kernel)
private theorem s45061x1_2 : Sum (candidate 45061) 193 3 253 := checked (by decide +kernel)
private theorem s45061x0_2 : Sum (candidate 45061) 1 195 377 := join (a:=1) (n:=192) (m:=3) (z:=124) (w:=253) s45061x0_1 s45061x1_2
private theorem p45061x0_1 : Sum (page 45061) 0 32 20466 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45061x1_2 : Sum (page 45061) 32 32 (-16482) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45061x0_2 : Sum (page 45061) 0 64 3984 := join (a:=0) (n:=32) (m:=32) (z:=20466) (w:=(-16482)) p45061x0_1 p45061x1_2
private theorem p45061x2_3 : Sum (page 45061) 64 32 (-21061) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45061x3_4 : Sum (page 45061) 96 15 31326 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45061x2_4 : Sum (page 45061) 64 47 10265 := join (a:=64) (n:=32) (m:=15) (z:=(-21061)) (w:=31326) p45061x2_3 p45061x3_4
private theorem p45061x0_4 : Sum (page 45061) 0 111 14249 := join (a:=0) (n:=64) (m:=47) (z:=3984) (w:=10265) p45061x0_2 p45061x2_4
private theorem r45061 : Mixed 45061 45062 := rect_one (certify (K:=195) (blocks:=111) (s:=377) (t:=14249) (by decide +kernel) s45061x0_2 p45061x0_4 (by decide +kernel))
private theorem g45061 : Mixed 45062 45077 := from_sparse (skip_interval (n:=15) (w:=0x100602038401a02018101602028203602) (by decide +kernel))
private theorem s45077x0_1 : Sum (candidate 45077) 1 192 51 := checked (by decide +kernel)
private theorem s45077x1_2 : Sum (candidate 45077) 193 3 239 := checked (by decide +kernel)
private theorem s45077x0_2 : Sum (candidate 45077) 1 195 290 := join (a:=1) (n:=192) (m:=3) (z:=51) (w:=239) s45077x0_1 s45077x1_2
private theorem p45077x0_1 : Sum (page 45077) 0 32 20394 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45077x1_2 : Sum (page 45077) 32 32 (-16423) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45077x0_2 : Sum (page 45077) 0 64 3971 := join (a:=0) (n:=32) (m:=32) (z:=20394) (w:=(-16423)) p45077x0_1 p45077x1_2
private theorem p45077x2_3 : Sum (page 45077) 64 32 (-20974) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45077x3_4 : Sum (page 45077) 96 15 31339 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45077x2_4 : Sum (page 45077) 64 47 10365 := join (a:=64) (n:=32) (m:=15) (z:=(-20974)) (w:=31339) p45077x2_3 p45077x3_4
private theorem p45077x0_4 : Sum (page 45077) 0 111 14336 := join (a:=0) (n:=64) (m:=47) (z:=3971) (w:=10365) p45077x0_2 p45077x2_4
private theorem r45077 : Mixed 45077 45078 := rect_one (certify (K:=195) (blocks:=111) (s:=290) (t:=14336) (by decide +kernel) s45077x0_2 p45077x0_4 (by decide +kernel))
private theorem g45077 : Mixed 45078 45083 := from_sparse (skip_interval (n:=5) (w:=0x2048207a02) (by decide +kernel))
private theorem s45083x0_1 : Sum (candidate 45083) 1 192 95 := checked (by decide +kernel)
private theorem s45083x1_2 : Sum (candidate 45083) 193 3 244 := checked (by decide +kernel)
private theorem s45083x0_2 : Sum (candidate 45083) 1 195 339 := join (a:=1) (n:=192) (m:=3) (z:=95) (w:=244) s45083x0_1 s45083x1_2
private theorem p45083x0_1 : Sum (page 45083) 0 32 20413 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45083x1_2 : Sum (page 45083) 32 32 (-16460) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45083x0_2 : Sum (page 45083) 0 64 3953 := join (a:=0) (n:=32) (m:=32) (z:=20413) (w:=(-16460)) p45083x0_1 p45083x1_2
private theorem p45083x2_3 : Sum (page 45083) 64 32 (-21005) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45083x3_4 : Sum (page 45083) 96 15 31339 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45083x2_4 : Sum (page 45083) 64 47 10334 := join (a:=64) (n:=32) (m:=15) (z:=(-21005)) (w:=31339) p45083x2_3 p45083x3_4
private theorem p45083x0_4 : Sum (page 45083) 0 111 14287 := join (a:=0) (n:=64) (m:=47) (z:=3953) (w:=10334) p45083x0_2 p45083x2_4
private theorem r45083 : Mixed 45083 45084 := rect_one (certify (K:=195) (blocks:=111) (s:=339) (t:=14287) (by decide +kernel) s45083x0_2 p45083x0_4 (by decide +kernel))
private theorem g45083 : Mixed 45084 45119 := from_sparse (skip_interval (n:=35) (w:=0x8a204028098a08018089e041580806100b8080e04048081a08028080604218081620018080a04) (by decide +kernel))
private theorem s45119x0_1 : Sum (candidate 45119) 1 192 177 := checked (by decide +kernel)
private theorem s45119x1_2 : Sum (candidate 45119) 193 2 174 := checked (by decide +kernel)
private theorem s45119x0_2 : Sum (candidate 45119) 1 194 351 := join (a:=1) (n:=192) (m:=2) (z:=177) (w:=174) s45119x0_1 s45119x1_2
private theorem p45119x0_1 : Sum (page 45119) 0 32 20432 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45119x1_2 : Sum (page 45119) 32 32 (-16501) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45119x0_2 : Sum (page 45119) 0 64 3931 := join (a:=0) (n:=32) (m:=32) (z:=20432) (w:=(-16501)) p45119x0_1 p45119x1_2
private theorem p45119x2_3 : Sum (page 45119) 64 32 (-21018) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45119x3_4 : Sum (page 45119) 96 15 31287 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45119x2_4 : Sum (page 45119) 64 47 10269 := join (a:=64) (n:=32) (m:=15) (z:=(-21018)) (w:=31287) p45119x2_3 p45119x3_4
private theorem p45119x0_4 : Sum (page 45119) 0 111 14200 := join (a:=0) (n:=64) (m:=47) (z:=3931) (w:=10269) p45119x0_2 p45119x2_4
private theorem r45119 : Mixed 45119 45120 := rect_one (certify (K:=194) (blocks:=111) (s:=351) (t:=14200) (by decide +kernel) s45119x0_2 p45119x0_4 (by decide +kernel))
private theorem g45119 : Mixed 45120 45121 := from_sparse (skip_interval (n:=1) (w:=0x40) (by decide +kernel))
private theorem s45121x0_1 : Sum (candidate 45121) 1 192 179 := checked (by decide +kernel)
private theorem s45121x1_2 : Sum (candidate 45121) 193 2 177 := checked (by decide +kernel)
private theorem s45121x0_2 : Sum (candidate 45121) 1 194 356 := join (a:=1) (n:=192) (m:=2) (z:=179) (w:=177) s45121x0_1 s45121x1_2
private theorem p45121x0_1 : Sum (page 45121) 0 32 20420 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45121x1_2 : Sum (page 45121) 32 32 (-16491) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45121x0_2 : Sum (page 45121) 0 64 3929 := join (a:=0) (n:=32) (m:=32) (z:=20420) (w:=(-16491)) p45121x0_1 p45121x1_2
private theorem p45121x2_3 : Sum (page 45121) 64 32 (-21024) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45121x3_4 : Sum (page 45121) 96 15 31290 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45121x2_4 : Sum (page 45121) 64 47 10266 := join (a:=64) (n:=32) (m:=15) (z:=(-21024)) (w:=31290) p45121x2_3 p45121x3_4
private theorem p45121x0_4 : Sum (page 45121) 0 111 14195 := join (a:=0) (n:=64) (m:=47) (z:=3929) (w:=10266) p45121x0_2 p45121x2_4
private theorem r45121 : Mixed 45121 45122 := rect_one (certify (K:=194) (blocks:=111) (s:=356) (t:=14195) (by decide +kernel) s45121x0_2 p45121x0_4 (by decide +kernel))
private theorem g45121 : Mixed 45122 45127 := from_sparse (skip_interval (n:=5) (w:=0x23e8100602) (by decide +kernel))
private theorem s45127x0_1 : Sum (candidate 45127) 1 192 163 := checked (by decide +kernel)
private theorem s45127x1_2 : Sum (candidate 45127) 193 2 170 := checked (by decide +kernel)
private theorem s45127x0_2 : Sum (candidate 45127) 1 194 333 := join (a:=1) (n:=192) (m:=2) (z:=163) (w:=170) s45127x0_1 s45127x1_2
private theorem p45127x0_1 : Sum (page 45127) 0 32 20396 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45127x1_2 : Sum (page 45127) 32 32 (-16464) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45127x0_2 : Sum (page 45127) 0 64 3932 := join (a:=0) (n:=32) (m:=32) (z:=20396) (w:=(-16464)) p45127x0_1 p45127x1_2
private theorem p45127x2_3 : Sum (page 45127) 64 32 (-21000) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45127x3_4 : Sum (page 45127) 96 15 31286 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45127x2_4 : Sum (page 45127) 64 47 10286 := join (a:=64) (n:=32) (m:=15) (z:=(-21000)) (w:=31286) p45127x2_3 p45127x3_4
private theorem p45127x0_4 : Sum (page 45127) 0 111 14218 := join (a:=0) (n:=64) (m:=47) (z:=3932) (w:=10286) p45127x0_2 p45127x2_4
private theorem r45127 : Mixed 45127 45128 := rect_one (certify (K:=194) (blocks:=111) (s:=333) (t:=14218) (by decide +kernel) s45127x0_2 p45127x0_4 (by decide +kernel))
private theorem g45127 : Mixed 45128 45131 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s45131x0_1 : Sum (candidate 45131) 1 192 130 := checked (by decide +kernel)
private theorem s45131x1_2 : Sum (candidate 45131) 193 2 171 := checked (by decide +kernel)
private theorem s45131x0_2 : Sum (candidate 45131) 1 194 301 := join (a:=1) (n:=192) (m:=2) (z:=130) (w:=171) s45131x0_1 s45131x1_2
private theorem p45131x0_1 : Sum (page 45131) 0 32 20407 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45131x1_2 : Sum (page 45131) 32 32 (-16476) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45131x0_2 : Sum (page 45131) 0 64 3931 := join (a:=0) (n:=32) (m:=32) (z:=20407) (w:=(-16476)) p45131x0_1 p45131x1_2
private theorem p45131x2_3 : Sum (page 45131) 64 32 (-20950) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45131x3_4 : Sum (page 45131) 96 15 31269 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45131x2_4 : Sum (page 45131) 64 47 10319 := join (a:=64) (n:=32) (m:=15) (z:=(-20950)) (w:=31269) p45131x2_3 p45131x3_4
private theorem p45131x0_4 : Sum (page 45131) 0 111 14250 := join (a:=0) (n:=64) (m:=47) (z:=3931) (w:=10319) p45131x0_2 p45131x2_4
private theorem r45131 : Mixed 45131 45132 := rect_one (certify (K:=194) (blocks:=111) (s:=301) (t:=14250) (by decide +kernel) s45131x0_2 p45131x0_4 (by decide +kernel))
private theorem g45131 : Mixed 45132 45137 := from_sparse (skip_interval (n:=5) (w:=0x1004808f204) (by decide +kernel))
private theorem s45137x0_1 : Sum (candidate 45137) 1 192 105 := checked (by decide +kernel)
private theorem s45137x1_2 : Sum (candidate 45137) 193 2 171 := checked (by decide +kernel)
private theorem s45137x0_2 : Sum (candidate 45137) 1 194 276 := join (a:=1) (n:=192) (m:=2) (z:=105) (w:=171) s45137x0_1 s45137x1_2
private theorem p45137x0_1 : Sum (page 45137) 0 32 20369 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45137x1_2 : Sum (page 45137) 32 32 (-16417) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45137x0_2 : Sum (page 45137) 0 64 3952 := join (a:=0) (n:=32) (m:=32) (z:=20369) (w:=(-16417)) p45137x0_1 p45137x1_2
private theorem p45137x2_3 : Sum (page 45137) 64 32 (-20927) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45137x3_4 : Sum (page 45137) 96 15 31250 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45137x2_4 : Sum (page 45137) 64 47 10323 := join (a:=64) (n:=32) (m:=15) (z:=(-20927)) (w:=31250) p45137x2_3 p45137x3_4
private theorem p45137x0_4 : Sum (page 45137) 0 111 14275 := join (a:=0) (n:=64) (m:=47) (z:=3952) (w:=10323) p45137x0_2 p45137x2_4
private theorem r45137 : Mixed 45137 45138 := rect_one (certify (K:=194) (blocks:=111) (s:=276) (t:=14275) (by decide +kernel) s45137x0_2 p45137x0_4 (by decide +kernel))
private theorem g45137 : Mixed 45138 45139 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s45139x0_1 : Sum (candidate 45139) 1 192 129 := checked (by decide +kernel)
private theorem s45139x1_2 : Sum (candidate 45139) 193 2 169 := checked (by decide +kernel)
private theorem s45139x0_2 : Sum (candidate 45139) 1 194 298 := join (a:=1) (n:=192) (m:=2) (z:=129) (w:=169) s45139x0_1 s45139x1_2
private theorem p45139x0_1 : Sum (page 45139) 0 32 20374 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45139x1_2 : Sum (page 45139) 32 32 (-16412) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45139x0_2 : Sum (page 45139) 0 64 3962 := join (a:=0) (n:=32) (m:=32) (z:=20374) (w:=(-16412)) p45139x0_1 p45139x1_2
private theorem p45139x2_3 : Sum (page 45139) 64 32 (-20965) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45139x3_4 : Sum (page 45139) 96 15 31256 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45139x2_4 : Sum (page 45139) 64 47 10291 := join (a:=64) (n:=32) (m:=15) (z:=(-20965)) (w:=31256) p45139x2_3 p45139x3_4
private theorem p45139x0_4 : Sum (page 45139) 0 111 14253 := join (a:=0) (n:=64) (m:=47) (z:=3962) (w:=10291) p45139x0_2 p45139x2_4
private theorem r45139 : Mixed 45139 45140 := rect_one (certify (K:=194) (blocks:=111) (s:=298) (t:=14253) (by decide +kernel) s45139x0_2 p45139x0_4 (by decide +kernel))
private theorem g45139 : Mixed 45140 45161 := from_sparse (skip_interval (n:=21) (w:=0x8018080e04028081220518081a04018080a08038080604) (by decide +kernel))
private theorem s45161x0_1 : Sum (candidate 45161) 1 192 89 := checked (by decide +kernel)
private theorem s45161x1_2 : Sum (candidate 45161) 193 2 185 := checked (by decide +kernel)
private theorem s45161x0_2 : Sum (candidate 45161) 1 194 274 := join (a:=1) (n:=192) (m:=2) (z:=89) (w:=185) s45161x0_1 s45161x1_2
private theorem p45161x0_1 : Sum (page 45161) 0 32 20374 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45161x1_2 : Sum (page 45161) 32 32 (-16414) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45161x0_2 : Sum (page 45161) 0 64 3960 := join (a:=0) (n:=32) (m:=32) (z:=20374) (w:=(-16414)) p45161x0_1 p45161x1_2
private theorem p45161x2_3 : Sum (page 45161) 64 32 (-20916) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45161x3_4 : Sum (page 45161) 96 15 31233 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45161x2_4 : Sum (page 45161) 64 47 10317 := join (a:=64) (n:=32) (m:=15) (z:=(-20916)) (w:=31233) p45161x2_3 p45161x3_4
private theorem p45161x0_4 : Sum (page 45161) 0 111 14277 := join (a:=0) (n:=64) (m:=47) (z:=3960) (w:=10317) p45161x0_2 p45161x2_4
private theorem r45161 : Mixed 45161 45162 := rect_one (certify (K:=194) (blocks:=111) (s:=274) (t:=14277) (by decide +kernel) s45161x0_2 p45161x0_4 (by decide +kernel))
private theorem g45161 : Mixed 45162 45179 := from_sparse (skip_interval (n:=17) (w:=0x2018203202638103602088405e02018102602) (by decide +kernel))
private theorem s45179x0_1 : Sum (candidate 45179) 1 192 138 := checked (by decide +kernel)
private theorem s45179x1_2 : Sum (candidate 45179) 193 2 172 := checked (by decide +kernel)
private theorem s45179x0_2 : Sum (candidate 45179) 1 194 310 := join (a:=1) (n:=192) (m:=2) (z:=138) (w:=172) s45179x0_1 s45179x1_2
private theorem p45179x0_1 : Sum (page 45179) 0 32 20380 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45179x1_2 : Sum (page 45179) 32 32 (-16378) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45179x0_2 : Sum (page 45179) 0 64 4002 := join (a:=0) (n:=32) (m:=32) (z:=20380) (w:=(-16378)) p45179x0_1 p45179x1_2
private theorem p45179x2_3 : Sum (page 45179) 64 32 (-20934) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45179x3_4 : Sum (page 45179) 96 15 31173 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45179x2_4 : Sum (page 45179) 64 47 10239 := join (a:=64) (n:=32) (m:=15) (z:=(-20934)) (w:=31173) p45179x2_3 p45179x3_4
private theorem p45179x0_4 : Sum (page 45179) 0 111 14241 := join (a:=0) (n:=64) (m:=47) (z:=4002) (w:=10239) p45179x0_2 p45179x2_4
private theorem r45179 : Mixed 45179 45180 := rect_one (certify (K:=194) (blocks:=111) (s:=310) (t:=14241) (by decide +kernel) s45179x0_2 p45179x0_4 (by decide +kernel))
private theorem g45179 : Mixed 45180 45181 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s45181x0_1 : Sum (candidate 45181) 1 192 161 := checked (by decide +kernel)
private theorem s45181x1_2 : Sum (candidate 45181) 193 2 170 := checked (by decide +kernel)
private theorem s45181x0_2 : Sum (candidate 45181) 1 194 331 := join (a:=1) (n:=192) (m:=2) (z:=161) (w:=170) s45181x0_1 s45181x1_2
private theorem p45181x0_1 : Sum (page 45181) 0 32 20374 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45181x1_2 : Sum (page 45181) 32 32 (-16367) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45181x0_2 : Sum (page 45181) 0 64 4007 := join (a:=0) (n:=32) (m:=32) (z:=20374) (w:=(-16367)) p45181x0_1 p45181x1_2
private theorem p45181x2_3 : Sum (page 45181) 64 32 (-20962) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45181x3_4 : Sum (page 45181) 96 15 31175 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45181x2_4 : Sum (page 45181) 64 47 10213 := join (a:=64) (n:=32) (m:=15) (z:=(-20962)) (w:=31175) p45181x2_3 p45181x3_4
private theorem p45181x0_4 : Sum (page 45181) 0 111 14220 := join (a:=0) (n:=64) (m:=47) (z:=4007) (w:=10213) p45181x0_2 p45181x2_4
private theorem r45181 : Mixed 45181 45182 := rect_one (certify (K:=194) (blocks:=111) (s:=331) (t:=14220) (by decide +kernel) s45181x0_2 p45181x0_4 (by decide +kernel))
private theorem g45181 : Mixed 45182 45191 := from_sparse (skip_interval (n:=9) (w:=0x204810920202a000602) (by decide +kernel))
private theorem s45191x0_1 : Sum (candidate 45191) 1 192 150 := checked (by decide +kernel)
private theorem s45191x1_2 : Sum (candidate 45191) 193 2 176 := checked (by decide +kernel)
private theorem s45191x0_2 : Sum (candidate 45191) 1 194 326 := join (a:=1) (n:=192) (m:=2) (z:=150) (w:=176) s45191x0_1 s45191x1_2
private theorem p45191x0_1 : Sum (page 45191) 0 32 20377 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45191x1_2 : Sum (page 45191) 32 32 (-16372) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45191x0_2 : Sum (page 45191) 0 64 4005 := join (a:=0) (n:=32) (m:=32) (z:=20377) (w:=(-16372)) p45191x0_1 p45191x1_2
private theorem p45191x2_3 : Sum (page 45191) 64 32 (-20925) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45191x3_4 : Sum (page 45191) 96 15 31145 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45191x2_4 : Sum (page 45191) 64 47 10220 := join (a:=64) (n:=32) (m:=15) (z:=(-20925)) (w:=31145) p45191x2_3 p45191x3_4
private theorem p45191x0_4 : Sum (page 45191) 0 111 14225 := join (a:=0) (n:=64) (m:=47) (z:=4005) (w:=10220) p45191x0_2 p45191x2_4
private theorem r45191 : Mixed 45191 45192 := rect_one (certify (K:=194) (blocks:=111) (s:=326) (t:=14225) (by decide +kernel) s45191x0_2 p45191x0_4 (by decide +kernel))
private theorem g45191 : Mixed 45192 45197 := from_sparse (skip_interval (n:=5) (w:=0x4018085608) (by decide +kernel))
private theorem s45197x0_1 : Sum (candidate 45197) 1 192 241 := checked (by decide +kernel)
private theorem s45197x1_2 : Sum (candidate 45197) 193 2 178 := checked (by decide +kernel)
private theorem s45197x0_2 : Sum (candidate 45197) 1 194 419 := join (a:=1) (n:=192) (m:=2) (z:=241) (w:=178) s45197x0_1 s45197x1_2
private theorem p45197x0_1 : Sum (page 45197) 0 32 20351 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45197x1_2 : Sum (page 45197) 32 32 (-16391) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45197x0_2 : Sum (page 45197) 0 64 3960 := join (a:=0) (n:=32) (m:=32) (z:=20351) (w:=(-16391)) p45197x0_1 p45197x1_2
private theorem p45197x2_3 : Sum (page 45197) 64 32 (-20959) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45197x3_4 : Sum (page 45197) 96 15 31131 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45197x2_4 : Sum (page 45197) 64 47 10172 := join (a:=64) (n:=32) (m:=15) (z:=(-20959)) (w:=31131) p45197x2_3 p45197x3_4
private theorem p45197x0_4 : Sum (page 45197) 0 111 14132 := join (a:=0) (n:=64) (m:=47) (z:=3960) (w:=10172) p45197x0_2 p45197x2_4
private theorem r45197 : Mixed 45197 45198 := rect_one (certify (K:=194) (blocks:=111) (s:=419) (t:=14132) (by decide +kernel) s45197x0_2 p45197x0_4 (by decide +kernel))
private theorem g45197 : Mixed 45198 45233 := from_sparse (skip_interval (n:=35) (w:=0x4006020f81062020d8205202058100602338800a02018103a021a8201202028102202018400e02) (by decide +kernel))
private theorem s45233x0_1 : Sum (candidate 45233) 1 192 212 := checked (by decide +kernel)
private theorem s45233x1_2 : Sum (candidate 45233) 193 2 172 := checked (by decide +kernel)
private theorem s45233x0_2 : Sum (candidate 45233) 1 194 384 := join (a:=1) (n:=192) (m:=2) (z:=212) (w:=172) s45233x0_1 s45233x1_2
private theorem p45233x0_1 : Sum (page 45233) 0 32 20344 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45233x1_2 : Sum (page 45233) 32 32 (-16445) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45233x0_2 : Sum (page 45233) 0 64 3899 := join (a:=0) (n:=32) (m:=32) (z:=20344) (w:=(-16445)) p45233x0_1 p45233x1_2
private theorem p45233x2_3 : Sum (page 45233) 64 32 (-20903) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45233x3_4 : Sum (page 45233) 96 15 31171 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45233x2_4 : Sum (page 45233) 64 47 10268 := join (a:=64) (n:=32) (m:=15) (z:=(-20903)) (w:=31171) p45233x2_3 p45233x3_4
private theorem p45233x0_4 : Sum (page 45233) 0 111 14167 := join (a:=0) (n:=64) (m:=47) (z:=3899) (w:=10268) p45233x0_2 p45233x2_4
private theorem r45233 : Mixed 45233 45234 := rect_one (certify (K:=194) (blocks:=111) (s:=384) (t:=14167) (by decide +kernel) s45233x0_2 p45233x0_4 (by decide +kernel))
private theorem g45233 : Mixed 45234 45247 := from_sparse (skip_interval (n:=13) (w:=0x2028101202038202602018100a02) (by decide +kernel))
private theorem s45247x0_1 : Sum (candidate 45247) 1 192 251 := checked (by decide +kernel)
private theorem s45247x1_2 : Sum (candidate 45247) 193 2 171 := checked (by decide +kernel)
private theorem s45247x0_2 : Sum (candidate 45247) 1 194 422 := join (a:=1) (n:=192) (m:=2) (z:=251) (w:=171) s45247x0_1 s45247x1_2
private theorem p45247x0_1 : Sum (page 45247) 0 32 20325 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45247x1_2 : Sum (page 45247) 32 32 (-16420) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45247x0_2 : Sum (page 45247) 0 64 3905 := join (a:=0) (n:=32) (m:=32) (z:=20325) (w:=(-16420)) p45247x0_1 p45247x1_2
private theorem p45247x2_3 : Sum (page 45247) 64 32 (-20967) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45247x3_4 : Sum (page 45247) 96 15 31191 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45247x2_4 : Sum (page 45247) 64 47 10224 := join (a:=64) (n:=32) (m:=15) (z:=(-20967)) (w:=31191) p45247x2_3 p45247x3_4
private theorem p45247x0_4 : Sum (page 45247) 0 111 14129 := join (a:=0) (n:=64) (m:=47) (z:=3905) (w:=10224) p45247x0_2 p45247x2_4
private theorem r45247 : Mixed 45247 45248 := rect_one (certify (K:=194) (blocks:=111) (s:=422) (t:=14129) (by decide +kernel) s45247x0_2 p45247x0_4 (by decide +kernel))
private theorem g45247 : Mixed 45248 45259 := from_sparse (skip_interval (n:=11) (w:=0x94e08018081a04128080640) (by decide +kernel))
private theorem s45259x0_1 : Sum (candidate 45259) 1 192 195 := checked (by decide +kernel)
private theorem s45259x1_2 : Sum (candidate 45259) 193 2 162 := checked (by decide +kernel)
private theorem s45259x0_2 : Sum (candidate 45259) 1 194 357 := join (a:=1) (n:=192) (m:=2) (z:=195) (w:=162) s45259x0_1 s45259x1_2
private theorem p45259x0_1 : Sum (page 45259) 0 32 20350 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45259x1_2 : Sum (page 45259) 32 32 (-16359) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45259x0_2 : Sum (page 45259) 0 64 3991 := join (a:=0) (n:=32) (m:=32) (z:=20350) (w:=(-16359)) p45259x0_1 p45259x1_2
private theorem p45259x2_3 : Sum (page 45259) 64 32 (-20980) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45259x3_4 : Sum (page 45259) 96 15 31183 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45259x2_4 : Sum (page 45259) 64 47 10203 := join (a:=64) (n:=32) (m:=15) (z:=(-20980)) (w:=31183) p45259x2_3 p45259x3_4
private theorem p45259x0_4 : Sum (page 45259) 0 111 14194 := join (a:=0) (n:=64) (m:=47) (z:=3991) (w:=10203) p45259x0_2 p45259x2_4
private theorem r45259 : Mixed 45259 45260 := rect_one (certify (K:=194) (blocks:=111) (s:=357) (t:=14194) (by decide +kernel) s45259x0_2 p45259x0_4 (by decide +kernel))
private theorem g45259 : Mixed 45260 45263 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s45263x0_1 : Sum (candidate 45263) 1 192 246 := checked (by decide +kernel)
private theorem s45263x1_2 : Sum (candidate 45263) 193 2 162 := checked (by decide +kernel)
private theorem s45263x0_2 : Sum (candidate 45263) 1 194 408 := join (a:=1) (n:=192) (m:=2) (z:=246) (w:=162) s45263x0_1 s45263x1_2
private theorem p45263x0_1 : Sum (page 45263) 0 32 20325 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45263x1_2 : Sum (page 45263) 32 32 (-16373) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45263x0_2 : Sum (page 45263) 0 64 3952 := join (a:=0) (n:=32) (m:=32) (z:=20325) (w:=(-16373)) p45263x0_1 p45263x1_2
private theorem p45263x2_3 : Sum (page 45263) 64 32 (-20990) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45263x3_4 : Sum (page 45263) 96 15 31181 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45263x2_4 : Sum (page 45263) 64 47 10191 := join (a:=64) (n:=32) (m:=15) (z:=(-20990)) (w:=31181) p45263x2_3 p45263x3_4
private theorem p45263x0_4 : Sum (page 45263) 0 111 14143 := join (a:=0) (n:=64) (m:=47) (z:=3952) (w:=10191) p45263x0_2 p45263x2_4
private theorem r45263 : Mixed 45263 45264 := rect_one (certify (K:=194) (blocks:=111) (s:=408) (t:=14143) (by decide +kernel) s45263x0_2 p45263x0_4 (by decide +kernel))
private theorem g45263 : Mixed 45264 45281 := from_sparse (skip_interval (n:=17) (w:=0x202880826040c8080608088080e04018080a10) (by decide +kernel))
private theorem s45281x0_1 : Sum (candidate 45281) 1 192 120 := checked (by decide +kernel)
private theorem s45281x1_2 : Sum (candidate 45281) 193 2 160 := checked (by decide +kernel)
private theorem s45281x0_2 : Sum (candidate 45281) 1 194 280 := join (a:=1) (n:=192) (m:=2) (z:=120) (w:=160) s45281x0_1 s45281x1_2
private theorem p45281x0_1 : Sum (page 45281) 0 32 20264 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45281x1_2 : Sum (page 45281) 32 32 (-16276) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45281x0_2 : Sum (page 45281) 0 64 3988 := join (a:=0) (n:=32) (m:=32) (z:=20264) (w:=(-16276)) p45281x0_1 p45281x1_2
private theorem p45281x2_3 : Sum (page 45281) 64 32 (-20897) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45281x3_4 : Sum (page 45281) 96 15 31180 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45281x2_4 : Sum (page 45281) 64 47 10283 := join (a:=64) (n:=32) (m:=15) (z:=(-20897)) (w:=31180) p45281x2_3 p45281x3_4
private theorem p45281x0_4 : Sum (page 45281) 0 111 14271 := join (a:=0) (n:=64) (m:=47) (z:=3988) (w:=10283) p45281x0_2 p45281x2_4
private theorem r45281 : Mixed 45281 45282 := rect_one (certify (K:=194) (blocks:=111) (s:=280) (t:=14271) (by decide +kernel) s45281x0_2 p45281x0_4 (by decide +kernel))
private theorem g45281 : Mixed 45282 45289 := from_sparse (skip_interval (n:=7) (w:=0x201602018100e02) (by decide +kernel))
private theorem s45289x0_1 : Sum (candidate 45289) 1 192 173 := checked (by decide +kernel)
private theorem s45289x1_2 : Sum (candidate 45289) 193 2 160 := checked (by decide +kernel)
private theorem s45289x0_2 : Sum (candidate 45289) 1 194 333 := join (a:=1) (n:=192) (m:=2) (z:=173) (w:=160) s45289x0_1 s45289x1_2
private theorem p45289x0_1 : Sum (page 45289) 0 32 20297 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45289x1_2 : Sum (page 45289) 32 32 (-16360) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45289x0_2 : Sum (page 45289) 0 64 3937 := join (a:=0) (n:=32) (m:=32) (z:=20297) (w:=(-16360)) p45289x0_1 p45289x1_2
private theorem p45289x2_3 : Sum (page 45289) 64 32 (-20899) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45289x3_4 : Sum (page 45289) 96 15 31180 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45289x2_4 : Sum (page 45289) 64 47 10281 := join (a:=64) (n:=32) (m:=15) (z:=(-20899)) (w:=31180) p45289x2_3 p45289x3_4
private theorem p45289x0_4 : Sum (page 45289) 0 111 14218 := join (a:=0) (n:=64) (m:=47) (z:=3937) (w:=10281) p45289x0_2 p45289x2_4
private theorem r45289 : Mixed 45289 45290 := rect_one (certify (K:=194) (blocks:=111) (s:=333) (t:=14218) (by decide +kernel) s45289x0_2 p45289x0_4 (by decide +kernel))
private theorem g45289 : Mixed 45290 45293 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s45293x0_1 : Sum (candidate 45293) 1 192 179 := checked (by decide +kernel)
private theorem s45293x1_2 : Sum (candidate 45293) 193 2 157 := checked (by decide +kernel)
private theorem s45293x0_2 : Sum (candidate 45293) 1 194 336 := join (a:=1) (n:=192) (m:=2) (z:=179) (w:=157) s45293x0_1 s45293x1_2
private theorem p45293x0_1 : Sum (page 45293) 0 32 20301 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45293x1_2 : Sum (page 45293) 32 32 (-16369) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45293x0_2 : Sum (page 45293) 0 64 3932 := join (a:=0) (n:=32) (m:=32) (z:=20301) (w:=(-16369)) p45293x0_1 p45293x1_2
private theorem p45293x2_3 : Sum (page 45293) 64 32 (-20892) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45293x3_4 : Sum (page 45293) 96 15 31175 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45293x2_4 : Sum (page 45293) 64 47 10283 := join (a:=64) (n:=32) (m:=15) (z:=(-20892)) (w:=31175) p45293x2_3 p45293x3_4
private theorem p45293x0_4 : Sum (page 45293) 0 111 14215 := join (a:=0) (n:=64) (m:=47) (z:=3932) (w:=10283) p45293x0_2 p45293x2_4
private theorem r45293 : Mixed 45293 45294 := rect_one (certify (K:=194) (blocks:=111) (s:=336) (t:=14215) (by decide +kernel) s45293x0_2 p45293x0_4 (by decide +kernel))
private theorem g45293 : Mixed 45294 45307 := from_sparse (skip_interval (n:=13) (w:=0x20282006022c810c202048400a02) (by decide +kernel))
private theorem s45307x0_1 : Sum (candidate 45307) 1 192 180 := checked (by decide +kernel)
private theorem s45307x1_2 : Sum (candidate 45307) 193 2 157 := checked (by decide +kernel)
private theorem s45307x0_2 : Sum (candidate 45307) 1 194 337 := join (a:=1) (n:=192) (m:=2) (z:=180) (w:=157) s45307x0_1 s45307x1_2
private theorem p45307x0_1 : Sum (page 45307) 0 32 20376 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45307x1_2 : Sum (page 45307) 32 32 (-16406) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45307x0_2 : Sum (page 45307) 0 64 3970 := join (a:=0) (n:=32) (m:=32) (z:=20376) (w:=(-16406)) p45307x0_1 p45307x1_2
private theorem p45307x2_3 : Sum (page 45307) 64 32 (-20917) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45307x3_4 : Sum (page 45307) 96 15 31161 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45307x2_4 : Sum (page 45307) 64 47 10244 := join (a:=64) (n:=32) (m:=15) (z:=(-20917)) (w:=31161) p45307x2_3 p45307x3_4
private theorem p45307x0_4 : Sum (page 45307) 0 111 14214 := join (a:=0) (n:=64) (m:=47) (z:=3970) (w:=10244) p45307x0_2 p45307x2_4
private theorem r45307 : Mixed 45307 45308 := rect_one (certify (K:=194) (blocks:=111) (s:=337) (t:=14214) (by decide +kernel) s45307x0_2 p45307x0_4 (by decide +kernel))
private theorem g45307 : Mixed 45308 45317 := from_sparse (skip_interval (n:=9) (w:=0x404808e2b1038080604) (by decide +kernel))
private theorem s45317x0_1 : Sum (candidate 45317) 1 192 268 := checked (by decide +kernel)
private theorem s45317x1_2 : Sum (candidate 45317) 193 2 153 := checked (by decide +kernel)
private theorem s45317x0_2 : Sum (candidate 45317) 1 194 421 := join (a:=1) (n:=192) (m:=2) (z:=268) (w:=153) s45317x0_1 s45317x1_2
private theorem p45317x0_1 : Sum (page 45317) 0 32 20335 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45317x1_2 : Sum (page 45317) 32 32 (-16420) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45317x0_2 : Sum (page 45317) 0 64 3915 := join (a:=0) (n:=32) (m:=32) (z:=20335) (w:=(-16420)) p45317x0_1 p45317x1_2
private theorem p45317x2_3 : Sum (page 45317) 64 32 (-20929) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45317x3_4 : Sum (page 45317) 96 15 31144 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45317x2_4 : Sum (page 45317) 64 47 10215 := join (a:=64) (n:=32) (m:=15) (z:=(-20929)) (w:=31144) p45317x2_3 p45317x3_4
private theorem p45317x0_4 : Sum (page 45317) 0 111 14130 := join (a:=0) (n:=64) (m:=47) (z:=3915) (w:=10215) p45317x0_2 p45317x2_4
private theorem r45317 : Mixed 45317 45318 := rect_one (certify (K:=194) (blocks:=111) (s:=421) (t:=14130) (by decide +kernel) s45317x0_2 p45317x0_4 (by decide +kernel))
private theorem g45317 : Mixed 45318 45319 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s45319x0_1 : Sum (candidate 45319) 1 192 266 := checked (by decide +kernel)
private theorem s45319x1_2 : Sum (candidate 45319) 193 2 154 := checked (by decide +kernel)
private theorem s45319x0_2 : Sum (candidate 45319) 1 194 420 := join (a:=1) (n:=192) (m:=2) (z:=266) (w:=154) s45319x0_1 s45319x1_2
private theorem p45319x0_1 : Sum (page 45319) 0 32 20300 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45319x1_2 : Sum (page 45319) 32 32 (-16403) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45319x0_2 : Sum (page 45319) 0 64 3897 := join (a:=0) (n:=32) (m:=32) (z:=20300) (w:=(-16403)) p45319x0_1 p45319x1_2
private theorem p45319x2_3 : Sum (page 45319) 64 32 (-20918) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45319x3_4 : Sum (page 45319) 96 15 31152 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45319x2_4 : Sum (page 45319) 64 47 10234 := join (a:=64) (n:=32) (m:=15) (z:=(-20918)) (w:=31152) p45319x2_3 p45319x3_4
private theorem p45319x0_4 : Sum (page 45319) 0 111 14131 := join (a:=0) (n:=64) (m:=47) (z:=3897) (w:=10234) p45319x0_2 p45319x2_4
private theorem r45319 : Mixed 45319 45320 := rect_one (certify (K:=194) (blocks:=111) (s:=420) (t:=14131) (by decide +kernel) s45319x0_2 p45319x0_4 (by decide +kernel))
private theorem g45319 : Mixed 45320 45329 := from_sparse (skip_interval (n:=9) (w:=0x100180832041e8080608) (by decide +kernel))
private theorem s45329x0_1 : Sum (candidate 45329) 1 192 199 := checked (by decide +kernel)
private theorem s45329x1_2 : Sum (candidate 45329) 193 2 166 := checked (by decide +kernel)
private theorem s45329x0_2 : Sum (candidate 45329) 1 194 365 := join (a:=1) (n:=192) (m:=2) (z:=199) (w:=166) s45329x0_1 s45329x1_2
private theorem p45329x0_1 : Sum (page 45329) 0 32 20250 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45329x1_2 : Sum (page 45329) 32 32 (-16373) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45329x0_2 : Sum (page 45329) 0 64 3877 := join (a:=0) (n:=32) (m:=32) (z:=20250) (w:=(-16373)) p45329x0_1 p45329x1_2
private theorem p45329x2_3 : Sum (page 45329) 64 32 (-20822) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45329x3_4 : Sum (page 45329) 96 15 31131 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45329x2_4 : Sum (page 45329) 64 47 10309 := join (a:=64) (n:=32) (m:=15) (z:=(-20822)) (w:=31131) p45329x2_3 p45329x3_4
private theorem p45329x0_4 : Sum (page 45329) 0 111 14186 := join (a:=0) (n:=64) (m:=47) (z:=3877) (w:=10309) p45329x0_2 p45329x2_4
private theorem r45329 : Mixed 45329 45330 := rect_one (certify (K:=194) (blocks:=111) (s:=365) (t:=14186) (by decide +kernel) s45329x0_2 p45329x0_4 (by decide +kernel))
private theorem g45329 : Mixed 45330 45337 := from_sparse (skip_interval (n:=7) (w:=0x200a020d8101602) (by decide +kernel))
private theorem s45337x0_1 : Sum (candidate 45337) 1 192 157 := checked (by decide +kernel)
private theorem s45337x1_2 : Sum (candidate 45337) 193 2 160 := checked (by decide +kernel)
private theorem s45337x0_2 : Sum (candidate 45337) 1 194 317 := join (a:=1) (n:=192) (m:=2) (z:=157) (w:=160) s45337x0_1 s45337x1_2
private theorem p45337x0_1 : Sum (page 45337) 0 32 20255 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45337x1_2 : Sum (page 45337) 32 32 (-16361) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45337x0_2 : Sum (page 45337) 0 64 3894 := join (a:=0) (n:=32) (m:=32) (z:=20255) (w:=(-16361)) p45337x0_1 p45337x1_2
private theorem p45337x2_3 : Sum (page 45337) 64 32 (-20797) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45337x3_4 : Sum (page 45337) 96 15 31137 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45337x2_4 : Sum (page 45337) 64 47 10340 := join (a:=64) (n:=32) (m:=15) (z:=(-20797)) (w:=31137) p45337x2_3 p45337x3_4
private theorem p45337x0_4 : Sum (page 45337) 0 111 14234 := join (a:=0) (n:=64) (m:=47) (z:=3894) (w:=10340) p45337x0_2 p45337x2_4
private theorem r45337 : Mixed 45337 45338 := rect_one (certify (K:=194) (blocks:=111) (s:=317) (t:=14234) (by decide +kernel) s45337x0_2 p45337x0_4 (by decide +kernel))
private theorem g45337 : Mixed 45338 45341 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s45341x0_1 : Sum (candidate 45341) 1 192 117 := checked (by decide +kernel)
private theorem s45341x1_2 : Sum (candidate 45341) 193 2 161 := checked (by decide +kernel)
private theorem s45341x0_2 : Sum (candidate 45341) 1 194 278 := join (a:=1) (n:=192) (m:=2) (z:=117) (w:=161) s45341x0_1 s45341x1_2
private theorem p45341x0_1 : Sum (page 45341) 0 32 20264 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45341x1_2 : Sum (page 45341) 32 32 (-16331) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45341x0_2 : Sum (page 45341) 0 64 3933 := join (a:=0) (n:=32) (m:=32) (z:=20264) (w:=(-16331)) p45341x0_1 p45341x1_2
private theorem p45341x2_3 : Sum (page 45341) 64 32 (-20816) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45341x3_4 : Sum (page 45341) 96 15 31156 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45341x2_4 : Sum (page 45341) 64 47 10340 := join (a:=64) (n:=32) (m:=15) (z:=(-20816)) (w:=31156) p45341x2_3 p45341x3_4
private theorem p45341x0_4 : Sum (page 45341) 0 111 14273 := join (a:=0) (n:=64) (m:=47) (z:=3933) (w:=10340) p45341x0_2 p45341x2_4
private theorem r45341 : Mixed 45341 45342 := rect_one (certify (K:=194) (blocks:=111) (s:=278) (t:=14273) (by decide +kernel) s45341x0_2 p45341x0_4 (by decide +kernel))
private theorem g45341 : Mixed 45342 45343 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s45343x0_1 : Sum (candidate 45343) 1 192 130 := checked (by decide +kernel)
private theorem s45343x1_2 : Sum (candidate 45343) 193 2 163 := checked (by decide +kernel)
private theorem s45343x0_2 : Sum (candidate 45343) 1 194 293 := join (a:=1) (n:=192) (m:=2) (z:=130) (w:=163) s45343x0_1 s45343x1_2
private theorem p45343x0_1 : Sum (page 45343) 0 32 20286 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45343x1_2 : Sum (page 45343) 32 32 (-16360) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45343x0_2 : Sum (page 45343) 0 64 3926 := join (a:=0) (n:=32) (m:=32) (z:=20286) (w:=(-16360)) p45343x0_1 p45343x1_2
private theorem p45343x2_3 : Sum (page 45343) 64 32 (-20821) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45343x3_4 : Sum (page 45343) 96 15 31153 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45343x2_4 : Sum (page 45343) 64 47 10332 := join (a:=64) (n:=32) (m:=15) (z:=(-20821)) (w:=31153) p45343x2_3 p45343x3_4
private theorem p45343x0_4 : Sum (page 45343) 0 111 14258 := join (a:=0) (n:=64) (m:=47) (z:=3926) (w:=10332) p45343x0_2 p45343x2_4
private theorem r45343 : Mixed 45343 45344 := rect_one (certify (K:=194) (blocks:=111) (s:=293) (t:=14258) (by decide +kernel) s45343x0_2 p45343x0_4 (by decide +kernel))
private theorem g45343 : Mixed 45344 45361 := from_sparse (skip_interval (n:=17) (w:=0x10218080604028080e0804808ca04448080620) (by decide +kernel))
private theorem s45361x0_1 : Sum (candidate 45361) 1 192 123 := checked (by decide +kernel)
private theorem s45361x1_2 : Sum (candidate 45361) 193 1 81 := checked (by decide +kernel)
private theorem s45361x0_2 : Sum (candidate 45361) 1 193 204 := join (a:=1) (n:=192) (m:=1) (z:=123) (w:=81) s45361x0_1 s45361x1_2
private theorem p45361x0_1 : Sum (page 45361) 0 32 20305 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45361x1_2 : Sum (page 45361) 32 32 (-16358) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45361x0_2 : Sum (page 45361) 0 64 3947 := join (a:=0) (n:=32) (m:=32) (z:=20305) (w:=(-16358)) p45361x0_1 p45361x1_2
private theorem p45361x2_3 : Sum (page 45361) 64 32 (-20811) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45361x3_4 : Sum (page 45361) 96 15 31136 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45361x2_4 : Sum (page 45361) 64 47 10325 := join (a:=64) (n:=32) (m:=15) (z:=(-20811)) (w:=31136) p45361x2_3 p45361x3_4
private theorem p45361x0_4 : Sum (page 45361) 0 111 14272 := join (a:=0) (n:=64) (m:=47) (z:=3947) (w:=10325) p45361x0_2 p45361x2_4
private theorem r45361 : Mixed 45361 45362 := rect_one (certify (K:=193) (blocks:=111) (s:=204) (t:=14272) (by decide +kernel) s45361x0_2 p45361x0_4 (by decide +kernel))
private theorem g45361 : Mixed 45362 45377 := from_sparse (skip_interval (n:=15) (w:=0x10006024e8107602048200e02028100602) (by decide +kernel))
private theorem s45377x0_1 : Sum (candidate 45377) 1 192 214 := checked (by decide +kernel)
private theorem s45377x1_2 : Sum (candidate 45377) 193 1 82 := checked (by decide +kernel)
private theorem s45377x0_2 : Sum (candidate 45377) 1 193 296 := join (a:=1) (n:=192) (m:=1) (z:=214) (w:=82) s45377x0_1 s45377x1_2
private theorem p45377x0_1 : Sum (page 45377) 0 32 20317 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45377x1_2 : Sum (page 45377) 32 32 (-16385) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45377x0_2 : Sum (page 45377) 0 64 3932 := join (a:=0) (n:=32) (m:=32) (z:=20317) (w:=(-16385)) p45377x0_1 p45377x1_2
private theorem p45377x2_3 : Sum (page 45377) 64 32 (-20851) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45377x3_4 : Sum (page 45377) 96 15 31099 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45377x2_4 : Sum (page 45377) 64 47 10248 := join (a:=64) (n:=32) (m:=15) (z:=(-20851)) (w:=31099) p45377x2_3 p45377x3_4
private theorem p45377x0_4 : Sum (page 45377) 0 111 14180 := join (a:=0) (n:=64) (m:=47) (z:=3932) (w:=10248) p45377x0_2 p45377x2_4
private theorem r45377 : Mixed 45377 45378 := rect_one (certify (K:=193) (blocks:=111) (s:=296) (t:=14180) (by decide +kernel) s45377x0_2 p45377x0_4 (by decide +kernel))
private theorem g45377 : Mixed 45378 45389 := from_sparse (skip_interval (n:=11) (w:=0x103602028201a02018102e02) (by decide +kernel))
private theorem s45389x0_1 : Sum (candidate 45389) 1 192 271 := checked (by decide +kernel)
private theorem s45389x1_2 : Sum (candidate 45389) 193 3 213 := checked (by decide +kernel)
private theorem s45389x0_2 : Sum (candidate 45389) 1 195 484 := join (a:=1) (n:=192) (m:=3) (z:=271) (w:=213) s45389x0_1 s45389x1_2
private theorem p45389x0_1 : Sum (page 45389) 0 32 20255 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45389x1_2 : Sum (page 45389) 32 32 (-16327) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45389x0_2 : Sum (page 45389) 0 64 3928 := join (a:=0) (n:=32) (m:=32) (z:=20255) (w:=(-16327)) p45389x0_1 p45389x1_2
private theorem p45389x2_3 : Sum (page 45389) 64 32 (-20870) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45389x3_4 : Sum (page 45389) 96 14 23089 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45389x2_4 : Sum (page 45389) 64 46 2219 := join (a:=64) (n:=32) (m:=14) (z:=(-20870)) (w:=23089) p45389x2_3 p45389x3_4
private theorem p45389x0_4 : Sum (page 45389) 0 110 6147 := join (a:=0) (n:=64) (m:=46) (z:=3928) (w:=2219) p45389x0_2 p45389x2_4
private theorem r45389 : Mixed 45389 45390 := rect_one (certify (K:=195) (blocks:=110) (s:=484) (t:=6147) (by decide +kernel) s45389x0_2 p45389x0_4 (by decide +kernel))
private theorem g45389 : Mixed 45390 45403 := from_sparse (skip_interval (n:=13) (w:=0x2298200602058100a02018402602) (by decide +kernel))
private theorem s45403x0_1 : Sum (candidate 45403) 1 192 309 := checked (by decide +kernel)
private theorem s45403x1_2 : Sum (candidate 45403) 193 3 195 := checked (by decide +kernel)
private theorem s45403x0_2 : Sum (candidate 45403) 1 195 504 := join (a:=1) (n:=192) (m:=3) (z:=309) (w:=195) s45403x0_1 s45403x1_2
private theorem p45403x0_1 : Sum (page 45403) 0 32 20287 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45403x1_2 : Sum (page 45403) 32 32 (-16382) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45403x0_2 : Sum (page 45403) 0 64 3905 := join (a:=0) (n:=32) (m:=32) (z:=20287) (w:=(-16382)) p45403x0_1 p45403x1_2
private theorem p45403x2_3 : Sum (page 45403) 64 32 (-20830) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45403x3_4 : Sum (page 45403) 96 14 23052 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45403x2_4 : Sum (page 45403) 64 46 2222 := join (a:=64) (n:=32) (m:=14) (z:=(-20830)) (w:=23052) p45403x2_3 p45403x3_4
private theorem p45403x0_4 : Sum (page 45403) 0 110 6127 := join (a:=0) (n:=64) (m:=46) (z:=3905) (w:=2222) p45403x0_2 p45403x2_4
private theorem r45403 : Mixed 45403 45404 := rect_one (certify (K:=195) (blocks:=110) (s:=504) (t:=6127) (by decide +kernel) s45403x0_2 p45403x0_4 (by decide +kernel))
private theorem g45403 : Mixed 45404 45413 := from_sparse (skip_interval (n:=9) (w:=0x4018080e20088081204) (by decide +kernel))
private theorem s45413x0_1 : Sum (candidate 45413) 1 192 365 := checked (by decide +kernel)
private theorem s45413x1_2 : Sum (candidate 45413) 193 3 195 := checked (by decide +kernel)
private theorem s45413x0_2 : Sum (candidate 45413) 1 195 560 := join (a:=1) (n:=192) (m:=3) (z:=365) (w:=195) s45413x0_1 s45413x1_2
private theorem p45413x0_1 : Sum (page 45413) 0 32 20222 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45413x1_2 : Sum (page 45413) 32 32 (-16333) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45413x0_2 : Sum (page 45413) 0 64 3889 := join (a:=0) (n:=32) (m:=32) (z:=20222) (w:=(-16333)) p45413x0_1 p45413x1_2
private theorem p45413x2_3 : Sum (page 45413) 64 32 (-20836) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45413x3_4 : Sum (page 45413) 96 14 23018 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45413x2_4 : Sum (page 45413) 64 46 2182 := join (a:=64) (n:=32) (m:=14) (z:=(-20836)) (w:=23018) p45413x2_3 p45413x3_4
private theorem p45413x0_4 : Sum (page 45413) 0 110 6071 := join (a:=0) (n:=64) (m:=46) (z:=3889) (w:=2182) p45413x0_2 p45413x2_4
private theorem r45413 : Mixed 45413 45414 := rect_one (certify (K:=195) (blocks:=110) (s:=560) (t:=6071) (by decide +kernel) s45413x0_2 p45413x0_4 (by decide +kernel))
private theorem g45413 : Mixed 45414 45427 := from_sparse (skip_interval (n:=13) (w:=0x20c84012021a8101602018200a02) (by decide +kernel))
private theorem s45427x0_1 : Sum (candidate 45427) 1 192 255 := checked (by decide +kernel)
private theorem s45427x1_2 : Sum (candidate 45427) 193 3 199 := checked (by decide +kernel)
private theorem s45427x0_2 : Sum (candidate 45427) 1 195 454 := join (a:=1) (n:=192) (m:=3) (z:=255) (w:=199) s45427x0_1 s45427x1_2
private theorem p45427x0_1 : Sum (page 45427) 0 32 20296 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45427x1_2 : Sum (page 45427) 32 32 (-16301) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45427x0_2 : Sum (page 45427) 0 64 3995 := join (a:=0) (n:=32) (m:=32) (z:=20296) (w:=(-16301)) p45427x0_1 p45427x1_2
private theorem p45427x2_3 : Sum (page 45427) 64 32 (-20834) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45427x3_4 : Sum (page 45427) 96 14 23016 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45427x2_4 : Sum (page 45427) 64 46 2182 := join (a:=64) (n:=32) (m:=14) (z:=(-20834)) (w:=23016) p45427x2_3 p45427x3_4
private theorem p45427x0_4 : Sum (page 45427) 0 110 6177 := join (a:=0) (n:=64) (m:=46) (z:=3995) (w:=2182) p45427x0_2 p45427x2_4
private theorem r45427 : Mixed 45427 45428 := rect_one (certify (K:=195) (blocks:=110) (s:=454) (t:=6177) (by decide +kernel) s45427x0_2 p45427x0_4 (by decide +kernel))
private theorem g45427 : Mixed 45428 45433 := from_sparse (skip_interval (n:=5) (w:=0x85a8080604) (by decide +kernel))
private theorem s45433x0_1 : Sum (candidate 45433) 1 192 339 := checked (by decide +kernel)
private theorem s45433x1_2 : Sum (candidate 45433) 193 3 203 := checked (by decide +kernel)
private theorem s45433x0_2 : Sum (candidate 45433) 1 195 542 := join (a:=1) (n:=192) (m:=3) (z:=339) (w:=203) s45433x0_1 s45433x1_2
private theorem p45433x0_1 : Sum (page 45433) 0 32 20295 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45433x1_2 : Sum (page 45433) 32 32 (-16328) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45433x0_2 : Sum (page 45433) 0 64 3967 := join (a:=0) (n:=32) (m:=32) (z:=20295) (w:=(-16328)) p45433x0_1 p45433x1_2
private theorem p45433x2_3 : Sum (page 45433) 64 32 (-20905) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45433x3_4 : Sum (page 45433) 96 14 23027 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45433x2_4 : Sum (page 45433) 64 46 2122 := join (a:=64) (n:=32) (m:=14) (z:=(-20905)) (w:=23027) p45433x2_3 p45433x3_4
private theorem p45433x0_4 : Sum (page 45433) 0 110 6089 := join (a:=0) (n:=64) (m:=46) (z:=3967) (w:=2122) p45433x0_2 p45433x2_4
private theorem r45433 : Mixed 45433 45434 := rect_one (certify (K:=195) (blocks:=110) (s:=542) (t:=6089) (by decide +kernel) s45433x0_2 p45433x0_4 (by decide +kernel))
private theorem g45433 : Mixed 45434 45439 := from_sparse (skip_interval (n:=5) (w:=0x2038100602) (by decide +kernel))
private theorem s45439x0_1 : Sum (candidate 45439) 1 192 325 := checked (by decide +kernel)
private theorem s45439x1_2 : Sum (candidate 45439) 193 3 202 := checked (by decide +kernel)
private theorem s45439x0_2 : Sum (candidate 45439) 1 195 527 := join (a:=1) (n:=192) (m:=3) (z:=325) (w:=202) s45439x0_1 s45439x1_2
private theorem p45439x0_1 : Sum (page 45439) 0 32 20268 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45439x1_2 : Sum (page 45439) 32 32 (-16287) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45439x0_2 : Sum (page 45439) 0 64 3981 := join (a:=0) (n:=32) (m:=32) (z:=20268) (w:=(-16287)) p45439x0_1 p45439x1_2
private theorem p45439x2_3 : Sum (page 45439) 64 32 (-20921) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45439x3_4 : Sum (page 45439) 96 14 23044 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45439x2_4 : Sum (page 45439) 64 46 2123 := join (a:=64) (n:=32) (m:=14) (z:=(-20921)) (w:=23044) p45439x2_3 p45439x3_4
private theorem p45439x0_4 : Sum (page 45439) 0 110 6104 := join (a:=0) (n:=64) (m:=46) (z:=3981) (w:=2123) p45439x0_2 p45439x2_4
private theorem r45439 : Mixed 45439 45440 := rect_one (certify (K:=195) (blocks:=110) (s:=527) (t:=6104) (by decide +kernel) s45439x0_2 p45439x0_4 (by decide +kernel))
private theorem g45439 : Mixed 45440 45481 := from_sparse (skip_interval (n:=41) (w:=0x80380812040c8084a20018085204098080608058095204048090610028080604038085e08018080a040e8097680) (by decide +kernel))
private theorem s45481x0_1 : Sum (candidate 45481) 1 192 313 := checked (by decide +kernel)
private theorem s45481x1_2 : Sum (candidate 45481) 193 3 192 := checked (by decide +kernel)
private theorem s45481x0_2 : Sum (candidate 45481) 1 195 505 := join (a:=1) (n:=192) (m:=3) (z:=313) (w:=192) s45481x0_1 s45481x1_2
private theorem p45481x0_1 : Sum (page 45481) 0 32 20257 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45481x1_2 : Sum (page 45481) 32 32 (-16381) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45481x0_2 : Sum (page 45481) 0 64 3876 := join (a:=0) (n:=32) (m:=32) (z:=20257) (w:=(-16381)) p45481x0_1 p45481x1_2
private theorem p45481x2_3 : Sum (page 45481) 64 32 (-20831) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45481x3_4 : Sum (page 45481) 96 14 23081 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45481x2_4 : Sum (page 45481) 64 46 2250 := join (a:=64) (n:=32) (m:=14) (z:=(-20831)) (w:=23081) p45481x2_3 p45481x3_4
private theorem p45481x0_4 : Sum (page 45481) 0 110 6126 := join (a:=0) (n:=64) (m:=46) (z:=3876) (w:=2250) p45481x0_2 p45481x2_4
private theorem r45481 : Mixed 45481 45482 := rect_one (certify (K:=195) (blocks:=110) (s:=505) (t:=6126) (by decide +kernel) s45481x0_2 p45481x0_4 (by decide +kernel))
private theorem g45481 : Mixed 45482 45491 := from_sparse (skip_interval (n:=9) (w:=0x2018401a02028100602) (by decide +kernel))
private theorem s45491x0_1 : Sum (candidate 45491) 1 192 301 := checked (by decide +kernel)
private theorem s45491x1_2 : Sum (candidate 45491) 193 3 186 := checked (by decide +kernel)
private theorem s45491x0_2 : Sum (candidate 45491) 1 195 487 := join (a:=1) (n:=192) (m:=3) (z:=301) (w:=186) s45491x0_1 s45491x1_2
private theorem p45491x0_1 : Sum (page 45491) 0 32 20251 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45491x1_2 : Sum (page 45491) 32 32 (-16381) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45491x0_2 : Sum (page 45491) 0 64 3870 := join (a:=0) (n:=32) (m:=32) (z:=20251) (w:=(-16381)) p45491x0_1 p45491x1_2
private theorem p45491x2_3 : Sum (page 45491) 64 32 (-20821) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45491x3_4 : Sum (page 45491) 96 14 23095 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45491x2_4 : Sum (page 45491) 64 46 2274 := join (a:=64) (n:=32) (m:=14) (z:=(-20821)) (w:=23095) p45491x2_3 p45491x3_4
private theorem p45491x0_4 : Sum (page 45491) 0 110 6144 := join (a:=0) (n:=64) (m:=46) (z:=3870) (w:=2274) p45491x0_2 p45491x2_4
private theorem r45491 : Mixed 45491 45492 := rect_one (certify (K:=195) (blocks:=110) (s:=487) (t:=6144) (by decide +kernel) s45491x0_2 p45491x0_4 (by decide +kernel))
private theorem g45491 : Mixed 45492 45497 := from_sparse (skip_interval (n:=5) (w:=0x80d8080e04) (by decide +kernel))
private theorem s45497x0_1 : Sum (candidate 45497) 1 192 273 := checked (by decide +kernel)
private theorem s45497x1_2 : Sum (candidate 45497) 193 3 178 := checked (by decide +kernel)
private theorem s45497x0_2 : Sum (candidate 45497) 1 195 451 := join (a:=1) (n:=192) (m:=3) (z:=273) (w:=178) s45497x0_1 s45497x1_2
private theorem p45497x0_1 : Sum (page 45497) 0 32 20266 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45497x1_2 : Sum (page 45497) 32 32 (-16373) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45497x0_2 : Sum (page 45497) 0 64 3893 := join (a:=0) (n:=32) (m:=32) (z:=20266) (w:=(-16373)) p45497x0_1 p45497x1_2
private theorem p45497x2_3 : Sum (page 45497) 64 32 (-20805) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45497x3_4 : Sum (page 45497) 96 14 23092 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p45497x2_4 : Sum (page 45497) 64 46 2287 := join (a:=64) (n:=32) (m:=14) (z:=(-20805)) (w:=23092) p45497x2_3 p45497x3_4
private theorem p45497x0_4 : Sum (page 45497) 0 110 6180 := join (a:=0) (n:=64) (m:=46) (z:=3893) (w:=2287) p45497x0_2 p45497x2_4
private theorem r45497 : Mixed 45497 45498 := rect_one (certify (K:=195) (blocks:=110) (s:=451) (t:=6180) (by decide +kernel) s45497x0_2 p45497x0_4 (by decide +kernel))
private theorem g45497 : Mixed 45498 45503 := from_sparse (skip_interval (n:=5) (w:=0x2018115a02) (by decide +kernel))
private theorem h0_1 : Mixed 44953 44954 := r44953
private theorem h1_2 : Mixed 44954 44959 := g44953
private theorem h2_3 : Mixed 44959 44960 := r44959
private theorem h1_3 : Mixed 44954 44960 := mixed_join (b:=44959) h1_2 h2_3
private theorem h0_3 : Mixed 44953 44960 := mixed_join (b:=44954) h0_1 h1_3
private theorem h3_4 : Mixed 44960 44963 := g44959
private theorem h4_5 : Mixed 44963 44964 := r44963
private theorem h5_6 : Mixed 44964 44971 := g44963
private theorem h4_6 : Mixed 44963 44971 := mixed_join (b:=44964) h4_5 h5_6
private theorem h3_6 : Mixed 44960 44971 := mixed_join (b:=44963) h3_4 h4_6
private theorem h0_6 : Mixed 44953 44971 := mixed_join (b:=44960) h0_3 h3_6
private theorem h6_7 : Mixed 44971 44972 := r44971
private theorem h7_8 : Mixed 44972 44983 := g44971
private theorem h8_9 : Mixed 44983 44984 := r44983
private theorem h7_9 : Mixed 44972 44984 := mixed_join (b:=44983) h7_8 h8_9
private theorem h6_9 : Mixed 44971 44984 := mixed_join (b:=44972) h6_7 h7_9
private theorem h9_10 : Mixed 44984 44987 := g44983
private theorem h10_11 : Mixed 44987 44988 := r44987
private theorem h11_12 : Mixed 44988 45007 := g44987
private theorem h10_12 : Mixed 44987 45007 := mixed_join (b:=44988) h10_11 h11_12
private theorem h9_12 : Mixed 44984 45007 := mixed_join (b:=44987) h9_10 h10_12
private theorem h6_12 : Mixed 44971 45007 := mixed_join (b:=44984) h6_9 h9_12
private theorem h0_12 : Mixed 44953 45007 := mixed_join (b:=44971) h0_6 h6_12
private theorem h12_13 : Mixed 45007 45008 := r45007
private theorem h13_14 : Mixed 45008 45013 := g45007
private theorem h14_15 : Mixed 45013 45014 := r45013
private theorem h13_15 : Mixed 45008 45014 := mixed_join (b:=45013) h13_14 h14_15
private theorem h12_15 : Mixed 45007 45014 := mixed_join (b:=45008) h12_13 h13_15
private theorem h15_16 : Mixed 45014 45053 := g45013
private theorem h16_17 : Mixed 45053 45054 := r45053
private theorem h17_18 : Mixed 45054 45061 := g45053
private theorem h16_18 : Mixed 45053 45061 := mixed_join (b:=45054) h16_17 h17_18
private theorem h15_18 : Mixed 45014 45061 := mixed_join (b:=45053) h15_16 h16_18
private theorem h12_18 : Mixed 45007 45061 := mixed_join (b:=45014) h12_15 h15_18
private theorem h18_19 : Mixed 45061 45062 := r45061
private theorem h19_20 : Mixed 45062 45077 := g45061
private theorem h20_21 : Mixed 45077 45078 := r45077
private theorem h19_21 : Mixed 45062 45078 := mixed_join (b:=45077) h19_20 h20_21
private theorem h18_21 : Mixed 45061 45078 := mixed_join (b:=45062) h18_19 h19_21
private theorem h21_22 : Mixed 45078 45083 := g45077
private theorem h22_23 : Mixed 45083 45084 := r45083
private theorem h23_24 : Mixed 45084 45119 := g45083
private theorem h22_24 : Mixed 45083 45119 := mixed_join (b:=45084) h22_23 h23_24
private theorem h21_24 : Mixed 45078 45119 := mixed_join (b:=45083) h21_22 h22_24
private theorem h18_24 : Mixed 45061 45119 := mixed_join (b:=45078) h18_21 h21_24
private theorem h12_24 : Mixed 45007 45119 := mixed_join (b:=45061) h12_18 h18_24
private theorem h0_24 : Mixed 44953 45119 := mixed_join (b:=45007) h0_12 h12_24
private theorem h24_25 : Mixed 45119 45120 := r45119
private theorem h25_26 : Mixed 45120 45121 := g45119
private theorem h26_27 : Mixed 45121 45122 := r45121
private theorem h25_27 : Mixed 45120 45122 := mixed_join (b:=45121) h25_26 h26_27
private theorem h24_27 : Mixed 45119 45122 := mixed_join (b:=45120) h24_25 h25_27
private theorem h27_28 : Mixed 45122 45127 := g45121
private theorem h28_29 : Mixed 45127 45128 := r45127
private theorem h29_30 : Mixed 45128 45131 := g45127
private theorem h28_30 : Mixed 45127 45131 := mixed_join (b:=45128) h28_29 h29_30
private theorem h27_30 : Mixed 45122 45131 := mixed_join (b:=45127) h27_28 h28_30
private theorem h24_30 : Mixed 45119 45131 := mixed_join (b:=45122) h24_27 h27_30
private theorem h30_31 : Mixed 45131 45132 := r45131
private theorem h31_32 : Mixed 45132 45137 := g45131
private theorem h32_33 : Mixed 45137 45138 := r45137
private theorem h31_33 : Mixed 45132 45138 := mixed_join (b:=45137) h31_32 h32_33
private theorem h30_33 : Mixed 45131 45138 := mixed_join (b:=45132) h30_31 h31_33
private theorem h33_34 : Mixed 45138 45139 := g45137
private theorem h34_35 : Mixed 45139 45140 := r45139
private theorem h35_36 : Mixed 45140 45161 := g45139
private theorem h34_36 : Mixed 45139 45161 := mixed_join (b:=45140) h34_35 h35_36
private theorem h33_36 : Mixed 45138 45161 := mixed_join (b:=45139) h33_34 h34_36
private theorem h30_36 : Mixed 45131 45161 := mixed_join (b:=45138) h30_33 h33_36
private theorem h24_36 : Mixed 45119 45161 := mixed_join (b:=45131) h24_30 h30_36
private theorem h36_37 : Mixed 45161 45162 := r45161
private theorem h37_38 : Mixed 45162 45179 := g45161
private theorem h38_39 : Mixed 45179 45180 := r45179
private theorem h37_39 : Mixed 45162 45180 := mixed_join (b:=45179) h37_38 h38_39
private theorem h36_39 : Mixed 45161 45180 := mixed_join (b:=45162) h36_37 h37_39
private theorem h39_40 : Mixed 45180 45181 := g45179
private theorem h40_41 : Mixed 45181 45182 := r45181
private theorem h41_42 : Mixed 45182 45191 := g45181
private theorem h40_42 : Mixed 45181 45191 := mixed_join (b:=45182) h40_41 h41_42
private theorem h39_42 : Mixed 45180 45191 := mixed_join (b:=45181) h39_40 h40_42
private theorem h36_42 : Mixed 45161 45191 := mixed_join (b:=45180) h36_39 h39_42
private theorem h42_43 : Mixed 45191 45192 := r45191
private theorem h43_44 : Mixed 45192 45197 := g45191
private theorem h44_45 : Mixed 45197 45198 := r45197
private theorem h43_45 : Mixed 45192 45198 := mixed_join (b:=45197) h43_44 h44_45
private theorem h42_45 : Mixed 45191 45198 := mixed_join (b:=45192) h42_43 h43_45
private theorem h45_46 : Mixed 45198 45233 := g45197
private theorem h46_47 : Mixed 45233 45234 := r45233
private theorem h47_48 : Mixed 45234 45247 := g45233
private theorem h46_48 : Mixed 45233 45247 := mixed_join (b:=45234) h46_47 h47_48
private theorem h45_48 : Mixed 45198 45247 := mixed_join (b:=45233) h45_46 h46_48
private theorem h42_48 : Mixed 45191 45247 := mixed_join (b:=45198) h42_45 h45_48
private theorem h36_48 : Mixed 45161 45247 := mixed_join (b:=45191) h36_42 h42_48
private theorem h24_48 : Mixed 45119 45247 := mixed_join (b:=45161) h24_36 h36_48
private theorem h0_48 : Mixed 44953 45247 := mixed_join (b:=45119) h0_24 h24_48
private theorem h48_49 : Mixed 45247 45248 := r45247
private theorem h49_50 : Mixed 45248 45259 := g45247
private theorem h50_51 : Mixed 45259 45260 := r45259
private theorem h49_51 : Mixed 45248 45260 := mixed_join (b:=45259) h49_50 h50_51
private theorem h48_51 : Mixed 45247 45260 := mixed_join (b:=45248) h48_49 h49_51
private theorem h51_52 : Mixed 45260 45263 := g45259
private theorem h52_53 : Mixed 45263 45264 := r45263
private theorem h53_54 : Mixed 45264 45281 := g45263
private theorem h52_54 : Mixed 45263 45281 := mixed_join (b:=45264) h52_53 h53_54
private theorem h51_54 : Mixed 45260 45281 := mixed_join (b:=45263) h51_52 h52_54
private theorem h48_54 : Mixed 45247 45281 := mixed_join (b:=45260) h48_51 h51_54
private theorem h54_55 : Mixed 45281 45282 := r45281
private theorem h55_56 : Mixed 45282 45289 := g45281
private theorem h56_57 : Mixed 45289 45290 := r45289
private theorem h55_57 : Mixed 45282 45290 := mixed_join (b:=45289) h55_56 h56_57
private theorem h54_57 : Mixed 45281 45290 := mixed_join (b:=45282) h54_55 h55_57
private theorem h57_58 : Mixed 45290 45293 := g45289
private theorem h58_59 : Mixed 45293 45294 := r45293
private theorem h59_60 : Mixed 45294 45307 := g45293
private theorem h58_60 : Mixed 45293 45307 := mixed_join (b:=45294) h58_59 h59_60
private theorem h57_60 : Mixed 45290 45307 := mixed_join (b:=45293) h57_58 h58_60
private theorem h54_60 : Mixed 45281 45307 := mixed_join (b:=45290) h54_57 h57_60
private theorem h48_60 : Mixed 45247 45307 := mixed_join (b:=45281) h48_54 h54_60
private theorem h60_61 : Mixed 45307 45308 := r45307
private theorem h61_62 : Mixed 45308 45317 := g45307
private theorem h62_63 : Mixed 45317 45318 := r45317
private theorem h61_63 : Mixed 45308 45318 := mixed_join (b:=45317) h61_62 h62_63
private theorem h60_63 : Mixed 45307 45318 := mixed_join (b:=45308) h60_61 h61_63
private theorem h63_64 : Mixed 45318 45319 := g45317
private theorem h64_65 : Mixed 45319 45320 := r45319
private theorem h65_66 : Mixed 45320 45329 := g45319
private theorem h64_66 : Mixed 45319 45329 := mixed_join (b:=45320) h64_65 h65_66
private theorem h63_66 : Mixed 45318 45329 := mixed_join (b:=45319) h63_64 h64_66
private theorem h60_66 : Mixed 45307 45329 := mixed_join (b:=45318) h60_63 h63_66
private theorem h66_67 : Mixed 45329 45330 := r45329
private theorem h67_68 : Mixed 45330 45337 := g45329
private theorem h68_69 : Mixed 45337 45338 := r45337
private theorem h67_69 : Mixed 45330 45338 := mixed_join (b:=45337) h67_68 h68_69
private theorem h66_69 : Mixed 45329 45338 := mixed_join (b:=45330) h66_67 h67_69
private theorem h69_70 : Mixed 45338 45341 := g45337
private theorem h70_71 : Mixed 45341 45342 := r45341
private theorem h71_72 : Mixed 45342 45343 := g45341
private theorem h70_72 : Mixed 45341 45343 := mixed_join (b:=45342) h70_71 h71_72
private theorem h69_72 : Mixed 45338 45343 := mixed_join (b:=45341) h69_70 h70_72
private theorem h66_72 : Mixed 45329 45343 := mixed_join (b:=45338) h66_69 h69_72
private theorem h60_72 : Mixed 45307 45343 := mixed_join (b:=45329) h60_66 h66_72
private theorem h48_72 : Mixed 45247 45343 := mixed_join (b:=45307) h48_60 h60_72
private theorem h72_73 : Mixed 45343 45344 := r45343
private theorem h73_74 : Mixed 45344 45361 := g45343
private theorem h74_75 : Mixed 45361 45362 := r45361
private theorem h73_75 : Mixed 45344 45362 := mixed_join (b:=45361) h73_74 h74_75
private theorem h72_75 : Mixed 45343 45362 := mixed_join (b:=45344) h72_73 h73_75
private theorem h75_76 : Mixed 45362 45377 := g45361
private theorem h76_77 : Mixed 45377 45378 := r45377
private theorem h77_78 : Mixed 45378 45389 := g45377
private theorem h76_78 : Mixed 45377 45389 := mixed_join (b:=45378) h76_77 h77_78
private theorem h75_78 : Mixed 45362 45389 := mixed_join (b:=45377) h75_76 h76_78
private theorem h72_78 : Mixed 45343 45389 := mixed_join (b:=45362) h72_75 h75_78
private theorem h78_79 : Mixed 45389 45390 := r45389
private theorem h79_80 : Mixed 45390 45403 := g45389
private theorem h80_81 : Mixed 45403 45404 := r45403
private theorem h79_81 : Mixed 45390 45404 := mixed_join (b:=45403) h79_80 h80_81
private theorem h78_81 : Mixed 45389 45404 := mixed_join (b:=45390) h78_79 h79_81
private theorem h81_82 : Mixed 45404 45413 := g45403
private theorem h82_83 : Mixed 45413 45414 := r45413
private theorem h83_84 : Mixed 45414 45427 := g45413
private theorem h82_84 : Mixed 45413 45427 := mixed_join (b:=45414) h82_83 h83_84
private theorem h81_84 : Mixed 45404 45427 := mixed_join (b:=45413) h81_82 h82_84
private theorem h78_84 : Mixed 45389 45427 := mixed_join (b:=45404) h78_81 h81_84
private theorem h72_84 : Mixed 45343 45427 := mixed_join (b:=45389) h72_78 h78_84
private theorem h84_85 : Mixed 45427 45428 := r45427
private theorem h85_86 : Mixed 45428 45433 := g45427
private theorem h86_87 : Mixed 45433 45434 := r45433
private theorem h85_87 : Mixed 45428 45434 := mixed_join (b:=45433) h85_86 h86_87
private theorem h84_87 : Mixed 45427 45434 := mixed_join (b:=45428) h84_85 h85_87
private theorem h87_88 : Mixed 45434 45439 := g45433
private theorem h88_89 : Mixed 45439 45440 := r45439
private theorem h89_90 : Mixed 45440 45481 := g45439
private theorem h88_90 : Mixed 45439 45481 := mixed_join (b:=45440) h88_89 h89_90
private theorem h87_90 : Mixed 45434 45481 := mixed_join (b:=45439) h87_88 h88_90
private theorem h84_90 : Mixed 45427 45481 := mixed_join (b:=45434) h84_87 h87_90
private theorem h90_91 : Mixed 45481 45482 := r45481
private theorem h91_92 : Mixed 45482 45491 := g45481
private theorem h92_93 : Mixed 45491 45492 := r45491
private theorem h91_93 : Mixed 45482 45492 := mixed_join (b:=45491) h91_92 h92_93
private theorem h90_93 : Mixed 45481 45492 := mixed_join (b:=45482) h90_91 h91_93
private theorem h93_94 : Mixed 45492 45497 := g45491
private theorem h94_95 : Mixed 45497 45498 := r45497
private theorem h95_96 : Mixed 45498 45503 := g45497
private theorem h94_96 : Mixed 45497 45503 := mixed_join (b:=45498) h94_95 h95_96
private theorem h93_96 : Mixed 45492 45503 := mixed_join (b:=45497) h93_94 h94_96
private theorem h90_96 : Mixed 45481 45503 := mixed_join (b:=45492) h90_93 h93_96
private theorem h84_96 : Mixed 45427 45503 := mixed_join (b:=45481) h84_90 h90_96
private theorem h72_96 : Mixed 45343 45503 := mixed_join (b:=45427) h72_84 h84_96
private theorem h48_96 : Mixed 45247 45503 := mixed_join (b:=45343) h48_72 h72_96
private theorem h0_96 : Mixed 44953 45503 := mixed_join (b:=45247) h0_48 h48_96
public theorem rows : Mixed 44953 45503 := h0_96
end ButheNumeric.Rect.RectGroup099
