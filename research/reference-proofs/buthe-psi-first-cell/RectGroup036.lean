module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup036
private theorem s14221x0_1 : Sum (candidate 14221) 1 192 833 := checked (by decide +kernel)
private theorem s14221x1_2 : Sum (candidate 14221) 193 156 (-2907) := checked (by decide +kernel)
private theorem s14221x0_2 : Sum (candidate 14221) 1 348 (-2074) := join (a:=1) (n:=192) (m:=156) (z:=833) (w:=(-2907)) s14221x0_1 s14221x1_2
private theorem p14221x0_1 : Sum (page 14221) 0 32 64742 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14221x1_2 : Sum (page 14221) 32 32 (-52175) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14221x2_3 : Sum (page 14221) 64 32 (-66699) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14221x1_3 : Sum (page 14221) 32 64 (-118874) := join (a:=32) (n:=32) (m:=32) (z:=(-52175)) (w:=(-66699)) p14221x1_2 p14221x2_3
private theorem p14221x0_3 : Sum (page 14221) 0 96 (-54132) := join (a:=0) (n:=32) (m:=64) (z:=64742) (w:=(-118874)) p14221x0_1 p14221x1_3
private theorem p14221x3_4 : Sum (page 14221) 96 32 47262 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14221x4_5 : Sum (page 14221) 128 32 7043 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14221x3_5 : Sum (page 14221) 96 64 54305 := join (a:=96) (n:=32) (m:=32) (z:=47262) (w:=7043) p14221x3_4 p14221x4_5
private theorem p14221x5_6 : Sum (page 14221) 160 32 2255 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14221x6_7 : Sum (page 14221) 192 5 3823 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14221x5_7 : Sum (page 14221) 160 37 6078 := join (a:=160) (n:=32) (m:=5) (z:=2255) (w:=3823) p14221x5_6 p14221x6_7
private theorem p14221x3_7 : Sum (page 14221) 96 101 60383 := join (a:=96) (n:=64) (m:=37) (z:=54305) (w:=6078) p14221x3_5 p14221x5_7
private theorem p14221x0_7 : Sum (page 14221) 0 197 6251 := join (a:=0) (n:=96) (m:=101) (z:=(-54132)) (w:=60383) p14221x0_3 p14221x3_7
private theorem r14221 : Mixed 14221 14222 := rect_one (certify (K:=348) (blocks:=197) (s:=(-2074)) (t:=6251) (by decide +kernel) s14221x0_2 p14221x0_7 (by decide +kernel))
private theorem g14221 : Mixed 14222 14243 := from_sparse (skip_interval (n:=21) (w:=0x2018803a020b8100602158200e020d81052020c8400602) (by decide +kernel))
private theorem s14243x0_1 : Sum (candidate 14243) 1 192 897 := checked (by decide +kernel)
private theorem s14243x1_2 : Sum (candidate 14243) 193 156 (-2917) := checked (by decide +kernel)
private theorem s14243x0_2 : Sum (candidate 14243) 1 348 (-2020) := join (a:=1) (n:=192) (m:=156) (z:=897) (w:=(-2917)) s14243x0_1 s14243x1_2
private theorem p14243x0_1 : Sum (page 14243) 0 32 64708 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14243x1_2 : Sum (page 14243) 32 32 (-52157) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14243x2_3 : Sum (page 14243) 64 32 (-66511) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14243x1_3 : Sum (page 14243) 32 64 (-118668) := join (a:=32) (n:=32) (m:=32) (z:=(-52157)) (w:=(-66511)) p14243x1_2 p14243x2_3
private theorem p14243x0_3 : Sum (page 14243) 0 96 (-53960) := join (a:=0) (n:=32) (m:=64) (z:=64708) (w:=(-118668)) p14243x0_1 p14243x1_3
private theorem p14243x3_4 : Sum (page 14243) 96 32 47188 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14243x4_5 : Sum (page 14243) 128 32 6929 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14243x3_5 : Sum (page 14243) 96 64 54117 := join (a:=96) (n:=32) (m:=32) (z:=47188) (w:=6929) p14243x3_4 p14243x4_5
private theorem p14243x5_6 : Sum (page 14243) 160 32 2238 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14243x6_7 : Sum (page 14243) 192 5 3802 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14243x5_7 : Sum (page 14243) 160 37 6040 := join (a:=160) (n:=32) (m:=5) (z:=2238) (w:=3802) p14243x5_6 p14243x6_7
private theorem p14243x3_7 : Sum (page 14243) 96 101 60157 := join (a:=96) (n:=64) (m:=37) (z:=54117) (w:=6040) p14243x3_5 p14243x5_7
private theorem p14243x0_7 : Sum (page 14243) 0 197 6197 := join (a:=0) (n:=96) (m:=101) (z:=(-53960)) (w:=60157) p14243x0_3 p14243x3_7
private theorem r14243 : Mixed 14243 14244 := rect_one (certify (K:=348) (blocks:=197) (s:=(-2020)) (t:=6197) (by decide +kernel) s14243x0_2 p14243x0_7 (by decide +kernel))
private theorem g14243 : Mixed 14244 14249 := from_sparse (skip_interval (n:=5) (w:=0x8048080a04) (by decide +kernel))
private theorem s14249x0_1 : Sum (candidate 14249) 1 192 787 := checked (by decide +kernel)
private theorem s14249x1_2 : Sum (candidate 14249) 193 155 (-2986) := checked (by decide +kernel)
private theorem s14249x0_2 : Sum (candidate 14249) 1 347 (-2199) := join (a:=1) (n:=192) (m:=155) (z:=787) (w:=(-2986)) s14249x0_1 s14249x1_2
private theorem p14249x0_1 : Sum (page 14249) 0 32 64707 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14249x1_2 : Sum (page 14249) 32 32 (-52102) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14249x2_3 : Sum (page 14249) 64 32 (-66539) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14249x1_3 : Sum (page 14249) 32 64 (-118641) := join (a:=32) (n:=32) (m:=32) (z:=(-52102)) (w:=(-66539)) p14249x1_2 p14249x2_3
private theorem p14249x0_3 : Sum (page 14249) 0 96 (-53934) := join (a:=0) (n:=32) (m:=64) (z:=64707) (w:=(-118641)) p14249x0_1 p14249x1_3
private theorem p14249x3_4 : Sum (page 14249) 96 32 47205 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14249x4_5 : Sum (page 14249) 128 32 7037 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14249x3_5 : Sum (page 14249) 96 64 54242 := join (a:=96) (n:=32) (m:=32) (z:=47205) (w:=7037) p14249x3_4 p14249x4_5
private theorem p14249x5_6 : Sum (page 14249) 160 32 2263 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14249x6_7 : Sum (page 14249) 192 5 3793 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14249x5_7 : Sum (page 14249) 160 37 6056 := join (a:=160) (n:=32) (m:=5) (z:=2263) (w:=3793) p14249x5_6 p14249x6_7
private theorem p14249x3_7 : Sum (page 14249) 96 101 60298 := join (a:=96) (n:=64) (m:=37) (z:=54242) (w:=6056) p14249x3_5 p14249x5_7
private theorem p14249x0_7 : Sum (page 14249) 0 197 6364 := join (a:=0) (n:=96) (m:=101) (z:=(-53934)) (w:=60298) p14249x0_3 p14249x3_7
private theorem r14249 : Mixed 14249 14250 := rect_one (certify (K:=347) (blocks:=197) (s:=(-2199)) (t:=6364) (by decide +kernel) s14249x0_2 p14249x0_7 (by decide +kernel))
private theorem g14249 : Mixed 14250 14251 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s14251x0_1 : Sum (candidate 14251) 1 192 828 := checked (by decide +kernel)
private theorem s14251x1_2 : Sum (candidate 14251) 193 155 (-2964) := checked (by decide +kernel)
private theorem s14251x0_2 : Sum (candidate 14251) 1 347 (-2136) := join (a:=1) (n:=192) (m:=155) (z:=828) (w:=(-2964)) s14251x0_1 s14251x1_2
private theorem p14251x0_1 : Sum (page 14251) 0 32 64601 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14251x1_2 : Sum (page 14251) 32 32 (-52089) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14251x2_3 : Sum (page 14251) 64 32 (-66515) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14251x1_3 : Sum (page 14251) 32 64 (-118604) := join (a:=32) (n:=32) (m:=32) (z:=(-52089)) (w:=(-66515)) p14251x1_2 p14251x2_3
private theorem p14251x0_3 : Sum (page 14251) 0 96 (-54003) := join (a:=0) (n:=32) (m:=64) (z:=64601) (w:=(-118604)) p14251x0_1 p14251x1_3
private theorem p14251x3_4 : Sum (page 14251) 96 32 47181 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14251x4_5 : Sum (page 14251) 128 32 7047 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14251x3_5 : Sum (page 14251) 96 64 54228 := join (a:=96) (n:=32) (m:=32) (z:=47181) (w:=7047) p14251x3_4 p14251x4_5
private theorem p14251x5_6 : Sum (page 14251) 160 32 2282 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14251x6_7 : Sum (page 14251) 192 5 3794 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14251x5_7 : Sum (page 14251) 160 37 6076 := join (a:=160) (n:=32) (m:=5) (z:=2282) (w:=3794) p14251x5_6 p14251x6_7
private theorem p14251x3_7 : Sum (page 14251) 96 101 60304 := join (a:=96) (n:=64) (m:=37) (z:=54228) (w:=6076) p14251x3_5 p14251x5_7
private theorem p14251x0_7 : Sum (page 14251) 0 197 6301 := join (a:=0) (n:=96) (m:=101) (z:=(-54003)) (w:=60304) p14251x0_3 p14251x3_7
private theorem r14251 : Mixed 14251 14252 := rect_one (certify (K:=347) (blocks:=197) (s:=(-2136)) (t:=6301) (by decide +kernel) s14251x0_2 p14251x0_7 (by decide +kernel))
private theorem g14251 : Mixed 14252 14281 := from_sparse (skip_interval (n:=29) (w:=0x83680806040c8080e40018082604058081208088081a04018086a10028080604) (by decide +kernel))
private theorem s14281x0_1 : Sum (candidate 14281) 1 192 734 := checked (by decide +kernel)
private theorem s14281x1_2 : Sum (candidate 14281) 193 155 (-2789) := checked (by decide +kernel)
private theorem s14281x0_2 : Sum (candidate 14281) 1 347 (-2055) := join (a:=1) (n:=192) (m:=155) (z:=734) (w:=(-2789)) s14281x0_1 s14281x1_2
private theorem p14281x0_1 : Sum (page 14281) 0 32 64509 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14281x1_2 : Sum (page 14281) 32 32 (-51971) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14281x2_3 : Sum (page 14281) 64 32 (-66417) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14281x1_3 : Sum (page 14281) 32 64 (-118388) := join (a:=32) (n:=32) (m:=32) (z:=(-51971)) (w:=(-66417)) p14281x1_2 p14281x2_3
private theorem p14281x0_3 : Sum (page 14281) 0 96 (-53879) := join (a:=0) (n:=32) (m:=64) (z:=64509) (w:=(-118388)) p14281x0_1 p14281x1_3
private theorem p14281x3_4 : Sum (page 14281) 96 32 47029 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14281x4_5 : Sum (page 14281) 128 32 7051 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14281x3_5 : Sum (page 14281) 96 64 54080 := join (a:=96) (n:=32) (m:=32) (z:=47029) (w:=7051) p14281x3_4 p14281x4_5
private theorem p14281x5_6 : Sum (page 14281) 160 32 2236 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14281x6_7 : Sum (page 14281) 192 5 3783 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14281x5_7 : Sum (page 14281) 160 37 6019 := join (a:=160) (n:=32) (m:=5) (z:=2236) (w:=3783) p14281x5_6 p14281x6_7
private theorem p14281x3_7 : Sum (page 14281) 96 101 60099 := join (a:=96) (n:=64) (m:=37) (z:=54080) (w:=6019) p14281x3_5 p14281x5_7
private theorem p14281x0_7 : Sum (page 14281) 0 197 6220 := join (a:=0) (n:=96) (m:=101) (z:=(-53879)) (w:=60099) p14281x0_3 p14281x3_7
private theorem r14281 : Mixed 14281 14282 := rect_one (certify (K:=347) (blocks:=197) (s:=(-2055)) (t:=6220) (by decide +kernel) s14281x0_2 p14281x0_7 (by decide +kernel))
private theorem g14281 : Mixed 14282 14293 := from_sparse (skip_interval (n:=11) (w:=0x103e02018400e02028103602) (by decide +kernel))
private theorem s14293x0_1 : Sum (candidate 14293) 1 192 707 := checked (by decide +kernel)
private theorem s14293x1_2 : Sum (candidate 14293) 193 154 (-2919) := checked (by decide +kernel)
private theorem s14293x0_2 : Sum (candidate 14293) 1 346 (-2212) := join (a:=1) (n:=192) (m:=154) (z:=707) (w:=(-2919)) s14293x0_1 s14293x1_2
private theorem p14293x0_1 : Sum (page 14293) 0 32 64401 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14293x1_2 : Sum (page 14293) 32 32 (-51919) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14293x2_3 : Sum (page 14293) 64 32 (-66311) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14293x1_3 : Sum (page 14293) 32 64 (-118230) := join (a:=32) (n:=32) (m:=32) (z:=(-51919)) (w:=(-66311)) p14293x1_2 p14293x2_3
private theorem p14293x0_3 : Sum (page 14293) 0 96 (-53829) := join (a:=0) (n:=32) (m:=64) (z:=64401) (w:=(-118230)) p14293x0_1 p14293x1_3
private theorem p14293x3_4 : Sum (page 14293) 96 32 47116 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14293x4_5 : Sum (page 14293) 128 32 6988 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14293x3_5 : Sum (page 14293) 96 64 54104 := join (a:=96) (n:=32) (m:=32) (z:=47116) (w:=6988) p14293x3_4 p14293x4_5
private theorem p14293x5_6 : Sum (page 14293) 160 32 2300 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14293x6_7 : Sum (page 14293) 192 5 3790 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14293x5_7 : Sum (page 14293) 160 37 6090 := join (a:=160) (n:=32) (m:=5) (z:=2300) (w:=3790) p14293x5_6 p14293x6_7
private theorem p14293x3_7 : Sum (page 14293) 96 101 60194 := join (a:=96) (n:=64) (m:=37) (z:=54104) (w:=6090) p14293x3_5 p14293x5_7
private theorem p14293x0_7 : Sum (page 14293) 0 197 6365 := join (a:=0) (n:=96) (m:=101) (z:=(-53829)) (w:=60194) p14293x0_3 p14293x3_7
private theorem r14293 : Mixed 14293 14294 := rect_one (certify (K:=346) (blocks:=197) (s:=(-2212)) (t:=6365) (by decide +kernel) s14293x0_2 p14293x0_7 (by decide +kernel))
private theorem g14293 : Mixed 14294 14303 := from_sparse (skip_interval (n:=9) (w:=0x2048109e02088200602) (by decide +kernel))
private theorem s14303x0_1 : Sum (candidate 14303) 1 192 729 := checked (by decide +kernel)
private theorem s14303x1_2 : Sum (candidate 14303) 193 156 (-2765) := checked (by decide +kernel)
private theorem s14303x0_2 : Sum (candidate 14303) 1 348 (-2036) := join (a:=1) (n:=192) (m:=156) (z:=729) (w:=(-2765)) s14303x0_1 s14303x1_2
private theorem p14303x0_1 : Sum (page 14303) 0 32 64385 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14303x1_2 : Sum (page 14303) 32 32 (-51840) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14303x2_3 : Sum (page 14303) 64 32 (-66279) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14303x1_3 : Sum (page 14303) 32 64 (-118119) := join (a:=32) (n:=32) (m:=32) (z:=(-51840)) (w:=(-66279)) p14303x1_2 p14303x2_3
private theorem p14303x0_3 : Sum (page 14303) 0 96 (-53734) := join (a:=0) (n:=32) (m:=64) (z:=64385) (w:=(-118119)) p14303x0_1 p14303x1_3
private theorem p14303x3_4 : Sum (page 14303) 96 32 46927 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14303x4_5 : Sum (page 14303) 128 32 6986 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14303x3_5 : Sum (page 14303) 96 64 53913 := join (a:=96) (n:=32) (m:=32) (z:=46927) (w:=6986) p14303x3_4 p14303x4_5
private theorem p14303x5_6 : Sum (page 14303) 160 32 2254 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14303x6_7 : Sum (page 14303) 192 4 (-744) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14303x5_7 : Sum (page 14303) 160 36 1510 := join (a:=160) (n:=32) (m:=4) (z:=2254) (w:=(-744)) p14303x5_6 p14303x6_7
private theorem p14303x3_7 : Sum (page 14303) 96 100 55423 := join (a:=96) (n:=64) (m:=36) (z:=53913) (w:=1510) p14303x3_5 p14303x5_7
private theorem p14303x0_7 : Sum (page 14303) 0 196 1689 := join (a:=0) (n:=96) (m:=100) (z:=(-53734)) (w:=55423) p14303x0_3 p14303x3_7
private theorem r14303 : Mixed 14303 14304 := rect_one (certify (K:=348) (blocks:=196) (s:=(-2036)) (t:=1689) (by decide +kernel) s14303x0_2 p14303x0_7 (by decide +kernel))
private theorem g14303 : Mixed 14304 14321 := from_sparse (skip_interval (n:=17) (w:=0x1004808ce04028080608058085204018080a20) (by decide +kernel))
private theorem s14321x0_1 : Sum (candidate 14321) 1 192 801 := checked (by decide +kernel)
private theorem s14321x1_2 : Sum (candidate 14321) 193 155 (-2864) := checked (by decide +kernel)
private theorem s14321x0_2 : Sum (candidate 14321) 1 347 (-2063) := join (a:=1) (n:=192) (m:=155) (z:=801) (w:=(-2864)) s14321x0_1 s14321x1_2
private theorem p14321x0_1 : Sum (page 14321) 0 32 64325 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14321x1_2 : Sum (page 14321) 32 32 (-51904) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14321x2_3 : Sum (page 14321) 64 32 (-66196) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14321x1_3 : Sum (page 14321) 32 64 (-118100) := join (a:=32) (n:=32) (m:=32) (z:=(-51904)) (w:=(-66196)) p14321x1_2 p14321x2_3
private theorem p14321x0_3 : Sum (page 14321) 0 96 (-53775) := join (a:=0) (n:=32) (m:=64) (z:=64325) (w:=(-118100)) p14321x0_1 p14321x1_3
private theorem p14321x3_4 : Sum (page 14321) 96 32 46935 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14321x4_5 : Sum (page 14321) 128 32 7013 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14321x3_5 : Sum (page 14321) 96 64 53948 := join (a:=96) (n:=32) (m:=32) (z:=46935) (w:=7013) p14321x3_4 p14321x4_5
private theorem p14321x5_6 : Sum (page 14321) 160 32 2280 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14321x6_7 : Sum (page 14321) 192 4 (-736) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14321x5_7 : Sum (page 14321) 160 36 1544 := join (a:=160) (n:=32) (m:=4) (z:=2280) (w:=(-736)) p14321x5_6 p14321x6_7
private theorem p14321x3_7 : Sum (page 14321) 96 100 55492 := join (a:=96) (n:=64) (m:=36) (z:=53948) (w:=1544) p14321x3_5 p14321x5_7
private theorem p14321x0_7 : Sum (page 14321) 0 196 1717 := join (a:=0) (n:=96) (m:=100) (z:=(-53775)) (w:=55492) p14321x0_3 p14321x3_7
private theorem r14321 : Mixed 14321 14322 := rect_one (certify (K:=347) (blocks:=196) (s:=(-2063)) (t:=1717) (by decide +kernel) s14321x0_2 p14321x0_7 (by decide +kernel))
private theorem g14321 : Mixed 14322 14323 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s14323x0_1 : Sum (candidate 14323) 1 192 812 := checked (by decide +kernel)
private theorem s14323x1_2 : Sum (candidate 14323) 193 155 (-2848) := checked (by decide +kernel)
private theorem s14323x0_2 : Sum (candidate 14323) 1 347 (-2036) := join (a:=1) (n:=192) (m:=155) (z:=812) (w:=(-2848)) s14323x0_1 s14323x1_2
private theorem p14323x0_1 : Sum (page 14323) 0 32 64305 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14323x1_2 : Sum (page 14323) 32 32 (-51856) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14323x2_3 : Sum (page 14323) 64 32 (-66204) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14323x1_3 : Sum (page 14323) 32 64 (-118060) := join (a:=32) (n:=32) (m:=32) (z:=(-51856)) (w:=(-66204)) p14323x1_2 p14323x2_3
private theorem p14323x0_3 : Sum (page 14323) 0 96 (-53755) := join (a:=0) (n:=32) (m:=64) (z:=64305) (w:=(-118060)) p14323x0_1 p14323x1_3
private theorem p14323x3_4 : Sum (page 14323) 96 32 46917 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14323x4_5 : Sum (page 14323) 128 32 7011 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14323x3_5 : Sum (page 14323) 96 64 53928 := join (a:=96) (n:=32) (m:=32) (z:=46917) (w:=7011) p14323x3_4 p14323x4_5
private theorem p14323x5_6 : Sum (page 14323) 160 32 2252 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14323x6_7 : Sum (page 14323) 192 4 (-735) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14323x5_7 : Sum (page 14323) 160 36 1517 := join (a:=160) (n:=32) (m:=4) (z:=2252) (w:=(-735)) p14323x5_6 p14323x6_7
private theorem p14323x3_7 : Sum (page 14323) 96 100 55445 := join (a:=96) (n:=64) (m:=36) (z:=53928) (w:=1517) p14323x3_5 p14323x5_7
private theorem p14323x0_7 : Sum (page 14323) 0 196 1690 := join (a:=0) (n:=96) (m:=100) (z:=(-53755)) (w:=55445) p14323x0_3 p14323x3_7
private theorem r14323 : Mixed 14323 14324 := rect_one (certify (K:=347) (blocks:=196) (s:=(-2036)) (t:=1690) (by decide +kernel) s14323x0_2 p14323x0_7 (by decide +kernel))
private theorem g14323 : Mixed 14324 14327 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s14327x0_1 : Sum (candidate 14327) 1 192 753 := checked (by decide +kernel)
private theorem s14327x1_2 : Sum (candidate 14327) 193 155 (-2830) := checked (by decide +kernel)
private theorem s14327x0_2 : Sum (candidate 14327) 1 347 (-2077) := join (a:=1) (n:=192) (m:=155) (z:=753) (w:=(-2830)) s14327x0_1 s14327x1_2
private theorem p14327x0_1 : Sum (page 14327) 0 32 64252 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14327x1_2 : Sum (page 14327) 32 32 (-51705) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14327x2_3 : Sum (page 14327) 64 32 (-66130) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14327x1_3 : Sum (page 14327) 32 64 (-117835) := join (a:=32) (n:=32) (m:=32) (z:=(-51705)) (w:=(-66130)) p14327x1_2 p14327x2_3
private theorem p14327x0_3 : Sum (page 14327) 0 96 (-53583) := join (a:=0) (n:=32) (m:=64) (z:=64252) (w:=(-117835)) p14327x0_1 p14327x1_3
private theorem p14327x3_4 : Sum (page 14327) 96 32 46846 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14327x4_5 : Sum (page 14327) 128 32 6923 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14327x3_5 : Sum (page 14327) 96 64 53769 := join (a:=96) (n:=32) (m:=32) (z:=46846) (w:=6923) p14327x3_4 p14327x4_5
private theorem p14327x5_6 : Sum (page 14327) 160 32 2278 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14327x6_7 : Sum (page 14327) 192 4 (-733) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14327x5_7 : Sum (page 14327) 160 36 1545 := join (a:=160) (n:=32) (m:=4) (z:=2278) (w:=(-733)) p14327x5_6 p14327x6_7
private theorem p14327x3_7 : Sum (page 14327) 96 100 55314 := join (a:=96) (n:=64) (m:=36) (z:=53769) (w:=1545) p14327x3_5 p14327x5_7
private theorem p14327x0_7 : Sum (page 14327) 0 196 1731 := join (a:=0) (n:=96) (m:=100) (z:=(-53583)) (w:=55314) p14327x0_3 p14327x3_7
private theorem r14327 : Mixed 14327 14328 := rect_one (certify (K:=347) (blocks:=196) (s:=(-2077)) (t:=1731) (by decide +kernel) s14327x0_2 p14327x0_7 (by decide +kernel))
private theorem g14327 : Mixed 14328 14341 := from_sparse (skip_interval (n:=13) (w:=0x4068087607028081604018080e08) (by decide +kernel))
private theorem s14341x0_1 : Sum (candidate 14341) 1 192 656 := checked (by decide +kernel)
private theorem s14341x1_2 : Sum (candidate 14341) 193 155 (-2733) := checked (by decide +kernel)
private theorem s14341x0_2 : Sum (candidate 14341) 1 347 (-2077) := join (a:=1) (n:=192) (m:=155) (z:=656) (w:=(-2733)) s14341x0_1 s14341x1_2
private theorem p14341x0_1 : Sum (page 14341) 0 32 64288 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14341x1_2 : Sum (page 14341) 32 32 (-51826) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14341x2_3 : Sum (page 14341) 64 32 (-66161) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14341x1_3 : Sum (page 14341) 32 64 (-117987) := join (a:=32) (n:=32) (m:=32) (z:=(-51826)) (w:=(-66161)) p14341x1_2 p14341x2_3
private theorem p14341x0_3 : Sum (page 14341) 0 96 (-53699) := join (a:=0) (n:=32) (m:=64) (z:=64288) (w:=(-117987)) p14341x0_1 p14341x1_3
private theorem p14341x3_4 : Sum (page 14341) 96 32 46914 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14341x4_5 : Sum (page 14341) 128 32 6956 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14341x3_5 : Sum (page 14341) 96 64 53870 := join (a:=96) (n:=32) (m:=32) (z:=46914) (w:=6956) p14341x3_4 p14341x4_5
private theorem p14341x5_6 : Sum (page 14341) 160 32 2289 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14341x6_7 : Sum (page 14341) 192 4 (-729) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14341x5_7 : Sum (page 14341) 160 36 1560 := join (a:=160) (n:=32) (m:=4) (z:=2289) (w:=(-729)) p14341x5_6 p14341x6_7
private theorem p14341x3_7 : Sum (page 14341) 96 100 55430 := join (a:=96) (n:=64) (m:=36) (z:=53870) (w:=1560) p14341x3_5 p14341x5_7
private theorem p14341x0_7 : Sum (page 14341) 0 196 1731 := join (a:=0) (n:=96) (m:=100) (z:=(-53699)) (w:=55430) p14341x0_3 p14341x3_7
private theorem r14341 : Mixed 14341 14342 := rect_one (certify (K:=347) (blocks:=196) (s:=(-2077)) (t:=1731) (by decide +kernel) s14341x0_2 p14341x0_7 (by decide +kernel))
private theorem g14341 : Mixed 14342 14347 := from_sparse (skip_interval (n:=5) (w:=0x2028200602) (by decide +kernel))
private theorem s14347x0_1 : Sum (candidate 14347) 1 192 665 := checked (by decide +kernel)
private theorem s14347x1_2 : Sum (candidate 14347) 193 155 (-2656) := checked (by decide +kernel)
private theorem s14347x0_2 : Sum (candidate 14347) 1 347 (-1991) := join (a:=1) (n:=192) (m:=155) (z:=665) (w:=(-2656)) s14347x0_1 s14347x1_2
private theorem p14347x0_1 : Sum (page 14347) 0 32 64200 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14347x1_2 : Sum (page 14347) 32 32 (-51683) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14347x2_3 : Sum (page 14347) 64 32 (-66084) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14347x1_3 : Sum (page 14347) 32 64 (-117767) := join (a:=32) (n:=32) (m:=32) (z:=(-51683)) (w:=(-66084)) p14347x1_2 p14347x2_3
private theorem p14347x0_3 : Sum (page 14347) 0 96 (-53567) := join (a:=0) (n:=32) (m:=64) (z:=64200) (w:=(-117767)) p14347x0_1 p14347x1_3
private theorem p14347x3_4 : Sum (page 14347) 96 32 46817 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14347x4_5 : Sum (page 14347) 128 32 6929 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14347x3_5 : Sum (page 14347) 96 64 53746 := join (a:=96) (n:=32) (m:=32) (z:=46817) (w:=6929) p14347x3_4 p14347x4_5
private theorem p14347x5_6 : Sum (page 14347) 160 32 2197 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14347x6_7 : Sum (page 14347) 192 4 (-731) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14347x5_7 : Sum (page 14347) 160 36 1466 := join (a:=160) (n:=32) (m:=4) (z:=2197) (w:=(-731)) p14347x5_6 p14347x6_7
private theorem p14347x3_7 : Sum (page 14347) 96 100 55212 := join (a:=96) (n:=64) (m:=36) (z:=53746) (w:=1466) p14347x3_5 p14347x5_7
private theorem p14347x0_7 : Sum (page 14347) 0 196 1645 := join (a:=0) (n:=96) (m:=100) (z:=(-53567)) (w:=55212) p14347x0_3 p14347x3_7
private theorem r14347 : Mixed 14347 14348 := rect_one (certify (K:=347) (blocks:=196) (s:=(-1991)) (t:=1645) (by decide +kernel) s14347x0_2 p14347x0_7 (by decide +kernel))
private theorem g14347 : Mixed 14348 14369 := from_sparse (skip_interval (n:=21) (w:=0x20018080a041a8080608298086204048083e10388080604) (by decide +kernel))
private theorem s14369x0_1 : Sum (candidate 14369) 1 192 418 := checked (by decide +kernel)
private theorem s14369x1_2 : Sum (candidate 14369) 193 154 (-2544) := checked (by decide +kernel)
private theorem s14369x0_2 : Sum (candidate 14369) 1 346 (-2126) := join (a:=1) (n:=192) (m:=154) (z:=418) (w:=(-2544)) s14369x0_1 s14369x1_2
private theorem p14369x0_1 : Sum (page 14369) 0 32 64105 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14369x1_2 : Sum (page 14369) 32 32 (-51564) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14369x2_3 : Sum (page 14369) 64 32 (-65959) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14369x1_3 : Sum (page 14369) 32 64 (-117523) := join (a:=32) (n:=32) (m:=32) (z:=(-51564)) (w:=(-65959)) p14369x1_2 p14369x2_3
private theorem p14369x0_3 : Sum (page 14369) 0 96 (-53418) := join (a:=0) (n:=32) (m:=64) (z:=64105) (w:=(-117523)) p14369x0_1 p14369x1_3
private theorem p14369x3_4 : Sum (page 14369) 96 32 46756 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14369x4_5 : Sum (page 14369) 128 32 6919 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14369x3_5 : Sum (page 14369) 96 64 53675 := join (a:=96) (n:=32) (m:=32) (z:=46756) (w:=6919) p14369x3_4 p14369x4_5
private theorem p14369x5_6 : Sum (page 14369) 160 32 2259 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14369x6_7 : Sum (page 14369) 192 4 (-735) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14369x5_7 : Sum (page 14369) 160 36 1524 := join (a:=160) (n:=32) (m:=4) (z:=2259) (w:=(-735)) p14369x5_6 p14369x6_7
private theorem p14369x3_7 : Sum (page 14369) 96 100 55199 := join (a:=96) (n:=64) (m:=36) (z:=53675) (w:=1524) p14369x3_5 p14369x5_7
private theorem p14369x0_7 : Sum (page 14369) 0 196 1781 := join (a:=0) (n:=96) (m:=100) (z:=(-53418)) (w:=55199) p14369x0_3 p14369x3_7
private theorem r14369 : Mixed 14369 14370 := rect_one (certify (K:=346) (blocks:=196) (s:=(-2126)) (t:=1781) (by decide +kernel) s14369x0_2 p14369x0_7 (by decide +kernel))
private theorem g14369 : Mixed 14370 14387 := from_sparse (skip_interval (n:=17) (w:=0x2018402602248100602058202e02048100e02) (by decide +kernel))
private theorem s14387x0_1 : Sum (candidate 14387) 1 192 531 := checked (by decide +kernel)
private theorem s14387x1_2 : Sum (candidate 14387) 193 154 (-2589) := checked (by decide +kernel)
private theorem s14387x0_2 : Sum (candidate 14387) 1 346 (-2058) := join (a:=1) (n:=192) (m:=154) (z:=531) (w:=(-2589)) s14387x0_1 s14387x1_2
private theorem p14387x0_1 : Sum (page 14387) 0 32 64008 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14387x1_2 : Sum (page 14387) 32 32 (-51568) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14387x2_3 : Sum (page 14387) 64 32 (-65861) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14387x1_3 : Sum (page 14387) 32 64 (-117429) := join (a:=32) (n:=32) (m:=32) (z:=(-51568)) (w:=(-65861)) p14387x1_2 p14387x2_3
private theorem p14387x0_3 : Sum (page 14387) 0 96 (-53421) := join (a:=0) (n:=32) (m:=64) (z:=64008) (w:=(-117429)) p14387x0_1 p14387x1_3
private theorem p14387x3_4 : Sum (page 14387) 96 32 46720 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14387x4_5 : Sum (page 14387) 128 32 6973 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14387x3_5 : Sum (page 14387) 96 64 53693 := join (a:=96) (n:=32) (m:=32) (z:=46720) (w:=6973) p14387x3_4 p14387x4_5
private theorem p14387x5_6 : Sum (page 14387) 160 32 2180 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14387x6_7 : Sum (page 14387) 192 4 (-739) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14387x5_7 : Sum (page 14387) 160 36 1441 := join (a:=160) (n:=32) (m:=4) (z:=2180) (w:=(-739)) p14387x5_6 p14387x6_7
private theorem p14387x3_7 : Sum (page 14387) 96 100 55134 := join (a:=96) (n:=64) (m:=36) (z:=53693) (w:=1441) p14387x3_5 p14387x5_7
private theorem p14387x0_7 : Sum (page 14387) 0 196 1713 := join (a:=0) (n:=96) (m:=100) (z:=(-53421)) (w:=55134) p14387x0_3 p14387x3_7
private theorem r14387 : Mixed 14387 14388 := rect_one (certify (K:=346) (blocks:=196) (s:=(-2058)) (t:=1713) (by decide +kernel) s14387x0_2 p14387x0_7 (by decide +kernel))
private theorem g14387 : Mixed 14388 14389 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s14389x0_1 : Sum (candidate 14389) 1 192 600 := checked (by decide +kernel)
private theorem s14389x1_2 : Sum (candidate 14389) 193 154 (-2563) := checked (by decide +kernel)
private theorem s14389x0_2 : Sum (candidate 14389) 1 346 (-1963) := join (a:=1) (n:=192) (m:=154) (z:=600) (w:=(-2563)) s14389x0_1 s14389x1_2
private theorem p14389x0_1 : Sum (page 14389) 0 32 64014 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14389x1_2 : Sum (page 14389) 32 32 (-51673) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14389x2_3 : Sum (page 14389) 64 32 (-65870) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14389x1_3 : Sum (page 14389) 32 64 (-117543) := join (a:=32) (n:=32) (m:=32) (z:=(-51673)) (w:=(-65870)) p14389x1_2 p14389x2_3
private theorem p14389x0_3 : Sum (page 14389) 0 96 (-53529) := join (a:=0) (n:=32) (m:=64) (z:=64014) (w:=(-117543)) p14389x0_1 p14389x1_3
private theorem p14389x3_4 : Sum (page 14389) 96 32 46695 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14389x4_5 : Sum (page 14389) 128 32 6946 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14389x3_5 : Sum (page 14389) 96 64 53641 := join (a:=96) (n:=32) (m:=32) (z:=46695) (w:=6946) p14389x3_4 p14389x4_5
private theorem p14389x5_6 : Sum (page 14389) 160 32 2224 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14389x6_7 : Sum (page 14389) 192 4 (-718) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14389x5_7 : Sum (page 14389) 160 36 1506 := join (a:=160) (n:=32) (m:=4) (z:=2224) (w:=(-718)) p14389x5_6 p14389x6_7
private theorem p14389x3_7 : Sum (page 14389) 96 100 55147 := join (a:=96) (n:=64) (m:=36) (z:=53641) (w:=1506) p14389x3_5 p14389x5_7
private theorem p14389x0_7 : Sum (page 14389) 0 196 1618 := join (a:=0) (n:=96) (m:=100) (z:=(-53529)) (w:=55147) p14389x0_3 p14389x3_7
private theorem r14389 : Mixed 14389 14390 := rect_one (certify (K:=346) (blocks:=196) (s:=(-1963)) (t:=1618) (by decide +kernel) s14389x0_2 p14389x0_7 (by decide +kernel))
private theorem g14389 : Mixed 14390 14401 := from_sparse (skip_interval (n:=11) (w:=0x1000e02018100a02128203602) (by decide +kernel))
private theorem s14401x0_1 : Sum (candidate 14401) 1 192 666 := checked (by decide +kernel)
private theorem s14401x1_2 : Sum (candidate 14401) 193 153 (-2683) := checked (by decide +kernel)
private theorem s14401x0_2 : Sum (candidate 14401) 1 345 (-2017) := join (a:=1) (n:=192) (m:=153) (z:=666) (w:=(-2683)) s14401x0_1 s14401x1_2
private theorem p14401x0_1 : Sum (page 14401) 0 32 63949 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14401x1_2 : Sum (page 14401) 32 32 (-51577) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14401x2_3 : Sum (page 14401) 64 32 (-65836) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14401x1_3 : Sum (page 14401) 32 64 (-117413) := join (a:=32) (n:=32) (m:=32) (z:=(-51577)) (w:=(-65836)) p14401x1_2 p14401x2_3
private theorem p14401x0_3 : Sum (page 14401) 0 96 (-53464) := join (a:=0) (n:=32) (m:=64) (z:=63949) (w:=(-117413)) p14401x0_1 p14401x1_3
private theorem p14401x3_4 : Sum (page 14401) 96 32 46704 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14401x4_5 : Sum (page 14401) 128 32 6959 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14401x3_5 : Sum (page 14401) 96 64 53663 := join (a:=96) (n:=32) (m:=32) (z:=46704) (w:=6959) p14401x3_4 p14401x4_5
private theorem p14401x5_6 : Sum (page 14401) 160 32 2221 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14401x6_7 : Sum (page 14401) 192 4 (-747) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14401x5_7 : Sum (page 14401) 160 36 1474 := join (a:=160) (n:=32) (m:=4) (z:=2221) (w:=(-747)) p14401x5_6 p14401x6_7
private theorem p14401x3_7 : Sum (page 14401) 96 100 55137 := join (a:=96) (n:=64) (m:=36) (z:=53663) (w:=1474) p14401x3_5 p14401x5_7
private theorem p14401x0_7 : Sum (page 14401) 0 196 1673 := join (a:=0) (n:=96) (m:=100) (z:=(-53464)) (w:=55137) p14401x0_3 p14401x3_7
private theorem r14401 : Mixed 14401 14402 := rect_one (certify (K:=345) (blocks:=196) (s:=(-2017)) (t:=1673) (by decide +kernel) s14401x0_2 p14401x0_7 (by decide +kernel))
private theorem g14401 : Mixed 14402 14407 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s14407x0_1 : Sum (candidate 14407) 1 192 607 := checked (by decide +kernel)
private theorem s14407x1_2 : Sum (candidate 14407) 193 153 (-2669) := checked (by decide +kernel)
private theorem s14407x0_2 : Sum (candidate 14407) 1 345 (-2062) := join (a:=1) (n:=192) (m:=153) (z:=607) (w:=(-2669)) s14407x0_1 s14407x1_2
private theorem p14407x0_1 : Sum (page 14407) 0 32 63867 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14407x1_2 : Sum (page 14407) 32 32 (-51444) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14407x2_3 : Sum (page 14407) 64 32 (-65795) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14407x1_3 : Sum (page 14407) 32 64 (-117239) := join (a:=32) (n:=32) (m:=32) (z:=(-51444)) (w:=(-65795)) p14407x1_2 p14407x2_3
private theorem p14407x0_3 : Sum (page 14407) 0 96 (-53372) := join (a:=0) (n:=32) (m:=64) (z:=63867) (w:=(-117239)) p14407x0_1 p14407x1_3
private theorem p14407x3_4 : Sum (page 14407) 96 32 46647 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14407x4_5 : Sum (page 14407) 128 32 6899 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14407x3_5 : Sum (page 14407) 96 64 53546 := join (a:=96) (n:=32) (m:=32) (z:=46647) (w:=6899) p14407x3_4 p14407x4_5
private theorem p14407x5_6 : Sum (page 14407) 160 32 2272 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14407x6_7 : Sum (page 14407) 192 4 (-728) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14407x5_7 : Sum (page 14407) 160 36 1544 := join (a:=160) (n:=32) (m:=4) (z:=2272) (w:=(-728)) p14407x5_6 p14407x6_7
private theorem p14407x3_7 : Sum (page 14407) 96 100 55090 := join (a:=96) (n:=64) (m:=36) (z:=53546) (w:=1544) p14407x3_5 p14407x5_7
private theorem p14407x0_7 : Sum (page 14407) 0 196 1718 := join (a:=0) (n:=96) (m:=100) (z:=(-53372)) (w:=55090) p14407x0_3 p14407x3_7
private theorem r14407 : Mixed 14407 14408 := rect_one (certify (K:=345) (blocks:=196) (s:=(-2062)) (t:=1718) (by decide +kernel) s14407x0_2 p14407x0_7 (by decide +kernel))
private theorem g14407 : Mixed 14408 14411 := from_sparse (skip_interval (n:=3) (w:=0x81208) (by decide +kernel))
private theorem s14411x0_1 : Sum (candidate 14411) 1 192 553 := checked (by decide +kernel)
private theorem s14411x1_2 : Sum (candidate 14411) 193 153 (-2597) := checked (by decide +kernel)
private theorem s14411x0_2 : Sum (candidate 14411) 1 345 (-2044) := join (a:=1) (n:=192) (m:=153) (z:=553) (w:=(-2597)) s14411x0_1 s14411x1_2
private theorem p14411x0_1 : Sum (page 14411) 0 32 63950 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14411x1_2 : Sum (page 14411) 32 32 (-51547) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14411x2_3 : Sum (page 14411) 64 32 (-65731) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14411x1_3 : Sum (page 14411) 32 64 (-117278) := join (a:=32) (n:=32) (m:=32) (z:=(-51547)) (w:=(-65731)) p14411x1_2 p14411x2_3
private theorem p14411x0_3 : Sum (page 14411) 0 96 (-53328) := join (a:=0) (n:=32) (m:=64) (z:=63950) (w:=(-117278)) p14411x0_1 p14411x1_3
private theorem p14411x3_4 : Sum (page 14411) 96 32 46605 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14411x4_5 : Sum (page 14411) 128 32 6910 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14411x3_5 : Sum (page 14411) 96 64 53515 := join (a:=96) (n:=32) (m:=32) (z:=46605) (w:=6910) p14411x3_4 p14411x4_5
private theorem p14411x5_6 : Sum (page 14411) 160 32 2249 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14411x6_7 : Sum (page 14411) 192 4 (-736) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14411x5_7 : Sum (page 14411) 160 36 1513 := join (a:=160) (n:=32) (m:=4) (z:=2249) (w:=(-736)) p14411x5_6 p14411x6_7
private theorem p14411x3_7 : Sum (page 14411) 96 100 55028 := join (a:=96) (n:=64) (m:=36) (z:=53515) (w:=1513) p14411x3_5 p14411x5_7
private theorem p14411x0_7 : Sum (page 14411) 0 196 1700 := join (a:=0) (n:=96) (m:=100) (z:=(-53328)) (w:=55028) p14411x0_3 p14411x3_7
private theorem r14411 : Mixed 14411 14412 := rect_one (certify (K:=345) (blocks:=196) (s:=(-2044)) (t:=1700) (by decide +kernel) s14411x0_2 p14411x0_7 (by decide +kernel))
private theorem g14411 : Mixed 14412 14419 := from_sparse (skip_interval (n:=7) (w:=0x81a10018080e04) (by decide +kernel))
private theorem s14419x0_1 : Sum (candidate 14419) 1 192 357 := checked (by decide +kernel)
private theorem s14419x1_2 : Sum (candidate 14419) 193 153 (-2459) := checked (by decide +kernel)
private theorem s14419x0_2 : Sum (candidate 14419) 1 345 (-2102) := join (a:=1) (n:=192) (m:=153) (z:=357) (w:=(-2459)) s14419x0_1 s14419x1_2
private theorem p14419x0_1 : Sum (page 14419) 0 32 63918 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14419x1_2 : Sum (page 14419) 32 32 (-51519) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14419x2_3 : Sum (page 14419) 64 32 (-65807) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14419x1_3 : Sum (page 14419) 32 64 (-117326) := join (a:=32) (n:=32) (m:=32) (z:=(-51519)) (w:=(-65807)) p14419x1_2 p14419x2_3
private theorem p14419x0_3 : Sum (page 14419) 0 96 (-53408) := join (a:=0) (n:=32) (m:=64) (z:=63918) (w:=(-117326)) p14419x0_1 p14419x1_3
private theorem p14419x3_4 : Sum (page 14419) 96 32 46690 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14419x4_5 : Sum (page 14419) 128 32 6950 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14419x3_5 : Sum (page 14419) 96 64 53640 := join (a:=96) (n:=32) (m:=32) (z:=46690) (w:=6950) p14419x3_4 p14419x4_5
private theorem p14419x5_6 : Sum (page 14419) 160 32 2246 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14419x6_7 : Sum (page 14419) 192 4 (-720) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14419x5_7 : Sum (page 14419) 160 36 1526 := join (a:=160) (n:=32) (m:=4) (z:=2246) (w:=(-720)) p14419x5_6 p14419x6_7
private theorem p14419x3_7 : Sum (page 14419) 96 100 55166 := join (a:=96) (n:=64) (m:=36) (z:=53640) (w:=1526) p14419x3_5 p14419x5_7
private theorem p14419x0_7 : Sum (page 14419) 0 196 1758 := join (a:=0) (n:=96) (m:=100) (z:=(-53408)) (w:=55166) p14419x0_3 p14419x3_7
private theorem r14419 : Mixed 14419 14420 := rect_one (certify (K:=345) (blocks:=196) (s:=(-2102)) (t:=1758) (by decide +kernel) s14419x0_2 p14419x0_7 (by decide +kernel))
private theorem g14419 : Mixed 14420 14423 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s14423x0_1 : Sum (candidate 14423) 1 192 386 := checked (by decide +kernel)
private theorem s14423x1_2 : Sum (candidate 14423) 193 153 (-2425) := checked (by decide +kernel)
private theorem s14423x0_2 : Sum (candidate 14423) 1 345 (-2039) := join (a:=1) (n:=192) (m:=153) (z:=386) (w:=(-2425)) s14423x0_1 s14423x1_2
private theorem p14423x0_1 : Sum (page 14423) 0 32 63876 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14423x1_2 : Sum (page 14423) 32 32 (-51459) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14423x2_3 : Sum (page 14423) 64 32 (-65762) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14423x1_3 : Sum (page 14423) 32 64 (-117221) := join (a:=32) (n:=32) (m:=32) (z:=(-51459)) (w:=(-65762)) p14423x1_2 p14423x2_3
private theorem p14423x0_3 : Sum (page 14423) 0 96 (-53345) := join (a:=0) (n:=32) (m:=64) (z:=63876) (w:=(-117221)) p14423x0_1 p14423x1_3
private theorem p14423x3_4 : Sum (page 14423) 96 32 46667 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14423x4_5 : Sum (page 14423) 128 32 6899 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14423x3_5 : Sum (page 14423) 96 64 53566 := join (a:=96) (n:=32) (m:=32) (z:=46667) (w:=6899) p14423x3_4 p14423x4_5
private theorem p14423x5_6 : Sum (page 14423) 160 32 2201 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14423x6_7 : Sum (page 14423) 192 4 (-727) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14423x5_7 : Sum (page 14423) 160 36 1474 := join (a:=160) (n:=32) (m:=4) (z:=2201) (w:=(-727)) p14423x5_6 p14423x6_7
private theorem p14423x3_7 : Sum (page 14423) 96 100 55040 := join (a:=96) (n:=64) (m:=36) (z:=53566) (w:=1474) p14423x3_5 p14423x5_7
private theorem p14423x0_7 : Sum (page 14423) 0 196 1695 := join (a:=0) (n:=96) (m:=100) (z:=(-53345)) (w:=55040) p14423x0_3 p14423x3_7
private theorem r14423 : Mixed 14423 14424 := rect_one (certify (K:=345) (blocks:=196) (s:=(-2039)) (t:=1695) (by decide +kernel) s14423x0_2 p14423x0_7 (by decide +kernel))
private theorem g14423 : Mixed 14424 14431 := from_sparse (skip_interval (n:=7) (w:=0x85e04048083208) (by decide +kernel))
private theorem s14431x0_1 : Sum (candidate 14431) 1 192 373 := checked (by decide +kernel)
private theorem s14431x1_2 : Sum (candidate 14431) 193 153 (-2479) := checked (by decide +kernel)
private theorem s14431x0_2 : Sum (candidate 14431) 1 345 (-2106) := join (a:=1) (n:=192) (m:=153) (z:=373) (w:=(-2479)) s14431x0_1 s14431x1_2
private theorem p14431x0_1 : Sum (page 14431) 0 32 63798 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14431x1_2 : Sum (page 14431) 32 32 (-51417) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14431x2_3 : Sum (page 14431) 64 32 (-65679) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14431x1_3 : Sum (page 14431) 32 64 (-117096) := join (a:=32) (n:=32) (m:=32) (z:=(-51417)) (w:=(-65679)) p14431x1_2 p14431x2_3
private theorem p14431x0_3 : Sum (page 14431) 0 96 (-53298) := join (a:=0) (n:=32) (m:=64) (z:=63798) (w:=(-117096)) p14431x0_1 p14431x1_3
private theorem p14431x3_4 : Sum (page 14431) 96 32 46536 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14431x4_5 : Sum (page 14431) 128 32 6942 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14431x3_5 : Sum (page 14431) 96 64 53478 := join (a:=96) (n:=32) (m:=32) (z:=46536) (w:=6942) p14431x3_4 p14431x4_5
private theorem p14431x5_6 : Sum (page 14431) 160 32 2294 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14431x6_7 : Sum (page 14431) 192 4 (-712) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14431x5_7 : Sum (page 14431) 160 36 1582 := join (a:=160) (n:=32) (m:=4) (z:=2294) (w:=(-712)) p14431x5_6 p14431x6_7
private theorem p14431x3_7 : Sum (page 14431) 96 100 55060 := join (a:=96) (n:=64) (m:=36) (z:=53478) (w:=1582) p14431x3_5 p14431x5_7
private theorem p14431x0_7 : Sum (page 14431) 0 196 1762 := join (a:=0) (n:=96) (m:=100) (z:=(-53298)) (w:=55060) p14431x0_3 p14431x3_7
private theorem r14431 : Mixed 14431 14432 := rect_one (certify (K:=345) (blocks:=196) (s:=(-2106)) (t:=1762) (by decide +kernel) s14431x0_2 p14431x0_7 (by decide +kernel))
private theorem g14431 : Mixed 14432 14437 := from_sparse (skip_interval (n:=5) (w:=0x4028080620) (by decide +kernel))
private theorem s14437x0_1 : Sum (candidate 14437) 1 192 536 := checked (by decide +kernel)
private theorem s14437x1_2 : Sum (candidate 14437) 193 153 (-2428) := checked (by decide +kernel)
private theorem s14437x0_2 : Sum (candidate 14437) 1 345 (-1892) := join (a:=1) (n:=192) (m:=153) (z:=536) (w:=(-2428)) s14437x0_1 s14437x1_2
private theorem p14437x0_1 : Sum (page 14437) 0 32 63785 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14437x1_2 : Sum (page 14437) 32 32 (-51477) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14437x2_3 : Sum (page 14437) 64 32 (-65715) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14437x1_3 : Sum (page 14437) 32 64 (-117192) := join (a:=32) (n:=32) (m:=32) (z:=(-51477)) (w:=(-65715)) p14437x1_2 p14437x2_3
private theorem p14437x0_3 : Sum (page 14437) 0 96 (-53407) := join (a:=0) (n:=32) (m:=64) (z:=63785) (w:=(-117192)) p14437x0_1 p14437x1_3
private theorem p14437x3_4 : Sum (page 14437) 96 32 46562 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14437x4_5 : Sum (page 14437) 128 32 6904 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14437x3_5 : Sum (page 14437) 96 64 53466 := join (a:=96) (n:=32) (m:=32) (z:=46562) (w:=6904) p14437x3_4 p14437x4_5
private theorem p14437x5_6 : Sum (page 14437) 160 32 2227 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14437x6_7 : Sum (page 14437) 192 4 (-738) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14437x5_7 : Sum (page 14437) 160 36 1489 := join (a:=160) (n:=32) (m:=4) (z:=2227) (w:=(-738)) p14437x5_6 p14437x6_7
private theorem p14437x3_7 : Sum (page 14437) 96 100 54955 := join (a:=96) (n:=64) (m:=36) (z:=53466) (w:=1489) p14437x3_5 p14437x5_7
private theorem p14437x0_7 : Sum (page 14437) 0 196 1548 := join (a:=0) (n:=96) (m:=100) (z:=(-53407)) (w:=54955) p14437x0_3 p14437x3_7
private theorem r14437 : Mixed 14437 14438 := rect_one (certify (K:=345) (blocks:=196) (s:=(-1892)) (t:=1548) (by decide +kernel) s14437x0_2 p14437x0_7 (by decide +kernel))
private theorem g14437 : Mixed 14438 14447 := from_sparse (skip_interval (n:=9) (w:=0x20d8101602038200602) (by decide +kernel))
private theorem s14447x0_1 : Sum (candidate 14447) 1 192 408 := checked (by decide +kernel)
private theorem s14447x1_2 : Sum (candidate 14447) 193 154 (-2554) := checked (by decide +kernel)
private theorem s14447x0_2 : Sum (candidate 14447) 1 346 (-2146) := join (a:=1) (n:=192) (m:=154) (z:=408) (w:=(-2554)) s14447x0_1 s14447x1_2
private theorem p14447x0_1 : Sum (page 14447) 0 32 63757 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14447x1_2 : Sum (page 14447) 32 32 (-51389) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14447x2_3 : Sum (page 14447) 64 32 (-65547) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14447x1_3 : Sum (page 14447) 32 64 (-116936) := join (a:=32) (n:=32) (m:=32) (z:=(-51389)) (w:=(-65547)) p14447x1_2 p14447x2_3
private theorem p14447x0_3 : Sum (page 14447) 0 96 (-53179) := join (a:=0) (n:=32) (m:=64) (z:=63757) (w:=(-116936)) p14447x0_1 p14447x1_3
private theorem p14447x3_4 : Sum (page 14447) 96 32 46608 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14447x4_5 : Sum (page 14447) 128 32 6890 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14447x3_5 : Sum (page 14447) 96 64 53498 := join (a:=96) (n:=32) (m:=32) (z:=46608) (w:=6890) p14447x3_4 p14447x4_5
private theorem p14447x5_6 : Sum (page 14447) 160 32 2193 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14447x6_7 : Sum (page 14447) 192 3 1365 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14447x5_7 : Sum (page 14447) 160 35 3558 := join (a:=160) (n:=32) (m:=3) (z:=2193) (w:=1365) p14447x5_6 p14447x6_7
private theorem p14447x3_7 : Sum (page 14447) 96 99 57056 := join (a:=96) (n:=64) (m:=35) (z:=53498) (w:=3558) p14447x3_5 p14447x5_7
private theorem p14447x0_7 : Sum (page 14447) 0 195 3877 := join (a:=0) (n:=96) (m:=99) (z:=(-53179)) (w:=57056) p14447x0_3 p14447x3_7
private theorem r14447 : Mixed 14447 14448 := rect_one (certify (K:=346) (blocks:=195) (s:=(-2146)) (t:=3877) (by decide +kernel) s14447x0_2 p14447x0_7 (by decide +kernel))
private theorem g14447 : Mixed 14448 14449 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s14449x0_1 : Sum (candidate 14449) 1 192 385 := checked (by decide +kernel)
private theorem s14449x1_2 : Sum (candidate 14449) 193 154 (-2488) := checked (by decide +kernel)
private theorem s14449x0_2 : Sum (candidate 14449) 1 346 (-2103) := join (a:=1) (n:=192) (m:=154) (z:=385) (w:=(-2488)) s14449x0_1 s14449x1_2
private theorem p14449x0_1 : Sum (page 14449) 0 32 63704 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14449x1_2 : Sum (page 14449) 32 32 (-51309) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14449x2_3 : Sum (page 14449) 64 32 (-65539) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14449x1_3 : Sum (page 14449) 32 64 (-116848) := join (a:=32) (n:=32) (m:=32) (z:=(-51309)) (w:=(-65539)) p14449x1_2 p14449x2_3
private theorem p14449x0_3 : Sum (page 14449) 0 96 (-53144) := join (a:=0) (n:=32) (m:=64) (z:=63704) (w:=(-116848)) p14449x0_1 p14449x1_3
private theorem p14449x3_4 : Sum (page 14449) 96 32 46521 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14449x4_5 : Sum (page 14449) 128 32 6878 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14449x3_5 : Sum (page 14449) 96 64 53399 := join (a:=96) (n:=32) (m:=32) (z:=46521) (w:=6878) p14449x3_4 p14449x4_5
private theorem p14449x5_6 : Sum (page 14449) 160 32 2220 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14449x6_7 : Sum (page 14449) 192 3 1359 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14449x5_7 : Sum (page 14449) 160 35 3579 := join (a:=160) (n:=32) (m:=3) (z:=2220) (w:=1359) p14449x5_6 p14449x6_7
private theorem p14449x3_7 : Sum (page 14449) 96 99 56978 := join (a:=96) (n:=64) (m:=35) (z:=53399) (w:=3579) p14449x3_5 p14449x5_7
private theorem p14449x0_7 : Sum (page 14449) 0 195 3834 := join (a:=0) (n:=96) (m:=99) (z:=(-53144)) (w:=56978) p14449x0_3 p14449x3_7
private theorem r14449 : Mixed 14449 14450 := rect_one (certify (K:=346) (blocks:=195) (s:=(-2103)) (t:=3834) (by decide +kernel) s14449x0_2 p14449x0_7 (by decide +kernel))
private theorem g14449 : Mixed 14450 14461 := from_sparse (skip_interval (n:=11) (w:=0x102602018200a02308100602) (by decide +kernel))
private theorem s14461x0_1 : Sum (candidate 14461) 1 192 356 := checked (by decide +kernel)
private theorem s14461x1_2 : Sum (candidate 14461) 193 154 (-2457) := checked (by decide +kernel)
private theorem s14461x0_2 : Sum (candidate 14461) 1 346 (-2101) := join (a:=1) (n:=192) (m:=154) (z:=356) (w:=(-2457)) s14461x0_1 s14461x1_2
private theorem p14461x0_1 : Sum (page 14461) 0 32 63699 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14461x1_2 : Sum (page 14461) 32 32 (-51380) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14461x2_3 : Sum (page 14461) 64 32 (-65469) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14461x1_3 : Sum (page 14461) 32 64 (-116849) := join (a:=32) (n:=32) (m:=32) (z:=(-51380)) (w:=(-65469)) p14461x1_2 p14461x2_3
private theorem p14461x0_3 : Sum (page 14461) 0 96 (-53150) := join (a:=0) (n:=32) (m:=64) (z:=63699) (w:=(-116849)) p14461x0_1 p14461x1_3
private theorem p14461x3_4 : Sum (page 14461) 96 32 46468 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14461x4_5 : Sum (page 14461) 128 32 6893 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14461x3_5 : Sum (page 14461) 96 64 53361 := join (a:=96) (n:=32) (m:=32) (z:=46468) (w:=6893) p14461x3_4 p14461x4_5
private theorem p14461x5_6 : Sum (page 14461) 160 32 2251 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14461x6_7 : Sum (page 14461) 192 3 1370 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14461x5_7 : Sum (page 14461) 160 35 3621 := join (a:=160) (n:=32) (m:=3) (z:=2251) (w:=1370) p14461x5_6 p14461x6_7
private theorem p14461x3_7 : Sum (page 14461) 96 99 56982 := join (a:=96) (n:=64) (m:=35) (z:=53361) (w:=3621) p14461x3_5 p14461x5_7
private theorem p14461x0_7 : Sum (page 14461) 0 195 3832 := join (a:=0) (n:=96) (m:=99) (z:=(-53150)) (w:=56982) p14461x0_3 p14461x3_7
private theorem r14461 : Mixed 14461 14462 := rect_one (certify (K:=346) (blocks:=195) (s:=(-2101)) (t:=3832) (by decide +kernel) s14461x0_2 p14461x0_7 (by decide +kernel))
private theorem g14461 : Mixed 14462 14479 := from_sparse (skip_interval (n:=17) (w:=0x20f8100602148203a02018102202029c41202) (by decide +kernel))
private theorem s14479x0_1 : Sum (candidate 14479) 1 192 362 := checked (by decide +kernel)
private theorem s14479x1_2 : Sum (candidate 14479) 193 153 (-2285) := checked (by decide +kernel)
private theorem s14479x0_2 : Sum (candidate 14479) 1 345 (-1923) := join (a:=1) (n:=192) (m:=153) (z:=362) (w:=(-2285)) s14479x0_1 s14479x1_2
private theorem p14479x0_1 : Sum (page 14479) 0 32 63608 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14479x1_2 : Sum (page 14479) 32 32 (-51189) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14479x2_3 : Sum (page 14479) 64 32 (-65474) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14479x1_3 : Sum (page 14479) 32 64 (-116663) := join (a:=32) (n:=32) (m:=32) (z:=(-51189)) (w:=(-65474)) p14479x1_2 p14479x2_3
private theorem p14479x0_3 : Sum (page 14479) 0 96 (-53055) := join (a:=0) (n:=32) (m:=64) (z:=63608) (w:=(-116663)) p14479x0_1 p14479x1_3
private theorem p14479x3_4 : Sum (page 14479) 96 32 46396 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14479x4_5 : Sum (page 14479) 128 32 6771 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14479x3_5 : Sum (page 14479) 96 64 53167 := join (a:=96) (n:=32) (m:=32) (z:=46396) (w:=6771) p14479x3_4 p14479x4_5
private theorem p14479x5_6 : Sum (page 14479) 160 32 2195 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14479x6_7 : Sum (page 14479) 192 3 1342 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14479x5_7 : Sum (page 14479) 160 35 3537 := join (a:=160) (n:=32) (m:=3) (z:=2195) (w:=1342) p14479x5_6 p14479x6_7
private theorem p14479x3_7 : Sum (page 14479) 96 99 56704 := join (a:=96) (n:=64) (m:=35) (z:=53167) (w:=3537) p14479x3_5 p14479x5_7
private theorem p14479x0_7 : Sum (page 14479) 0 195 3649 := join (a:=0) (n:=96) (m:=99) (z:=(-53055)) (w:=56704) p14479x0_3 p14479x3_7
private theorem r14479 : Mixed 14479 14480 := rect_one (certify (K:=345) (blocks:=195) (s:=(-1923)) (t:=3649) (by decide +kernel) s14479x0_2 p14479x0_7 (by decide +kernel))
private theorem g14479 : Mixed 14480 14489 := from_sparse (skip_interval (n:=9) (w:=0x8018080a04038081210) (by decide +kernel))
private theorem s14489x0_1 : Sum (candidate 14489) 1 192 159 := checked (by decide +kernel)
private theorem s14489x1_2 : Sum (candidate 14489) 193 153 (-2298) := checked (by decide +kernel)
private theorem s14489x0_2 : Sum (candidate 14489) 1 345 (-2139) := join (a:=1) (n:=192) (m:=153) (z:=159) (w:=(-2298)) s14489x0_1 s14489x1_2
private theorem p14489x0_1 : Sum (page 14489) 0 32 63571 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14489x1_2 : Sum (page 14489) 32 32 (-51182) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14489x2_3 : Sum (page 14489) 64 32 (-65417) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14489x1_3 : Sum (page 14489) 32 64 (-116599) := join (a:=32) (n:=32) (m:=32) (z:=(-51182)) (w:=(-65417)) p14489x1_2 p14489x2_3
private theorem p14489x0_3 : Sum (page 14489) 0 96 (-53028) := join (a:=0) (n:=32) (m:=64) (z:=63571) (w:=(-116599)) p14489x0_1 p14489x1_3
private theorem p14489x3_4 : Sum (page 14489) 96 32 46401 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14489x4_5 : Sum (page 14489) 128 32 6913 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14489x3_5 : Sum (page 14489) 96 64 53314 := join (a:=96) (n:=32) (m:=32) (z:=46401) (w:=6913) p14489x3_4 p14489x4_5
private theorem p14489x5_6 : Sum (page 14489) 160 32 2215 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14489x6_7 : Sum (page 14489) 192 3 1364 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14489x5_7 : Sum (page 14489) 160 35 3579 := join (a:=160) (n:=32) (m:=3) (z:=2215) (w:=1364) p14489x5_6 p14489x6_7
private theorem p14489x3_7 : Sum (page 14489) 96 99 56893 := join (a:=96) (n:=64) (m:=35) (z:=53314) (w:=3579) p14489x3_5 p14489x5_7
private theorem p14489x0_7 : Sum (page 14489) 0 195 3865 := join (a:=0) (n:=96) (m:=99) (z:=(-53028)) (w:=56893) p14489x0_3 p14489x3_7
private theorem r14489 : Mixed 14489 14490 := rect_one (certify (K:=345) (blocks:=195) (s:=(-2139)) (t:=3865) (by decide +kernel) s14489x0_2 p14489x0_7 (by decide +kernel))
private theorem g14489 : Mixed 14490 14503 := from_sparse (skip_interval (n:=13) (w:=0x208810a202038800a02018105602) (by decide +kernel))
private theorem s14503x0_1 : Sum (candidate 14503) 1 192 331 := checked (by decide +kernel)
private theorem s14503x1_2 : Sum (candidate 14503) 193 153 (-2449) := checked (by decide +kernel)
private theorem s14503x0_2 : Sum (candidate 14503) 1 345 (-2118) := join (a:=1) (n:=192) (m:=153) (z:=331) (w:=(-2449)) s14503x0_1 s14503x1_2
private theorem p14503x0_1 : Sum (page 14503) 0 32 63491 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14503x1_2 : Sum (page 14503) 32 32 (-51165) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14503x2_3 : Sum (page 14503) 64 32 (-65321) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14503x1_3 : Sum (page 14503) 32 64 (-116486) := join (a:=32) (n:=32) (m:=32) (z:=(-51165)) (w:=(-65321)) p14503x1_2 p14503x2_3
private theorem p14503x0_3 : Sum (page 14503) 0 96 (-52995) := join (a:=0) (n:=32) (m:=64) (z:=63491) (w:=(-116486)) p14503x0_1 p14503x1_3
private theorem p14503x3_4 : Sum (page 14503) 96 32 46308 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14503x4_5 : Sum (page 14503) 128 32 6931 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14503x3_5 : Sum (page 14503) 96 64 53239 := join (a:=96) (n:=32) (m:=32) (z:=46308) (w:=6931) p14503x3_4 p14503x4_5
private theorem p14503x5_6 : Sum (page 14503) 160 32 2231 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14503x6_7 : Sum (page 14503) 192 3 1369 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14503x5_7 : Sum (page 14503) 160 35 3600 := join (a:=160) (n:=32) (m:=3) (z:=2231) (w:=1369) p14503x5_6 p14503x6_7
private theorem p14503x3_7 : Sum (page 14503) 96 99 56839 := join (a:=96) (n:=64) (m:=35) (z:=53239) (w:=3600) p14503x3_5 p14503x5_7
private theorem p14503x0_7 : Sum (page 14503) 0 195 3844 := join (a:=0) (n:=96) (m:=99) (z:=(-52995)) (w:=56839) p14503x0_3 p14503x3_7
private theorem r14503 : Mixed 14503 14504 := rect_one (certify (K:=345) (blocks:=195) (s:=(-2118)) (t:=3844) (by decide +kernel) s14503x0_2 p14503x0_7 (by decide +kernel))
private theorem g14503 : Mixed 14504 14519 := from_sparse (skip_interval (n:=15) (w:=0x81204028082e100180816042c8080608) (by decide +kernel))
private theorem s14519x0_1 : Sum (candidate 14519) 1 192 189 := checked (by decide +kernel)
private theorem s14519x1_2 : Sum (candidate 14519) 193 152 (-2213) := checked (by decide +kernel)
private theorem s14519x0_2 : Sum (candidate 14519) 1 344 (-2024) := join (a:=1) (n:=192) (m:=152) (z:=189) (w:=(-2213)) s14519x0_1 s14519x1_2
private theorem p14519x0_1 : Sum (page 14519) 0 32 63452 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14519x1_2 : Sum (page 14519) 32 32 (-51117) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14519x2_3 : Sum (page 14519) 64 32 (-65302) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14519x1_3 : Sum (page 14519) 32 64 (-116419) := join (a:=32) (n:=32) (m:=32) (z:=(-51117)) (w:=(-65302)) p14519x1_2 p14519x2_3
private theorem p14519x0_3 : Sum (page 14519) 0 96 (-52967) := join (a:=0) (n:=32) (m:=64) (z:=63452) (w:=(-116419)) p14519x0_1 p14519x1_3
private theorem p14519x3_4 : Sum (page 14519) 96 32 46299 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14519x4_5 : Sum (page 14519) 128 32 6878 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14519x3_5 : Sum (page 14519) 96 64 53177 := join (a:=96) (n:=32) (m:=32) (z:=46299) (w:=6878) p14519x3_4 p14519x4_5
private theorem p14519x5_6 : Sum (page 14519) 160 32 2196 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14519x6_7 : Sum (page 14519) 192 3 1339 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14519x5_7 : Sum (page 14519) 160 35 3535 := join (a:=160) (n:=32) (m:=3) (z:=2196) (w:=1339) p14519x5_6 p14519x6_7
private theorem p14519x3_7 : Sum (page 14519) 96 99 56712 := join (a:=96) (n:=64) (m:=35) (z:=53177) (w:=3535) p14519x3_5 p14519x5_7
private theorem p14519x0_7 : Sum (page 14519) 0 195 3745 := join (a:=0) (n:=96) (m:=99) (z:=(-52967)) (w:=56712) p14519x0_3 p14519x3_7
private theorem r14519 : Mixed 14519 14520 := rect_one (certify (K:=344) (blocks:=195) (s:=(-2024)) (t:=3745) (by decide +kernel) s14519x0_2 p14519x0_7 (by decide +kernel))
private theorem g14519 : Mixed 14520 14533 := from_sparse (skip_interval (n:=13) (w:=0x4058080640248083204018081a08) (by decide +kernel))
private theorem s14533x0_1 : Sum (candidate 14533) 1 192 160 := checked (by decide +kernel)
private theorem s14533x1_2 : Sum (candidate 14533) 193 152 (-2243) := checked (by decide +kernel)
private theorem s14533x0_2 : Sum (candidate 14533) 1 344 (-2083) := join (a:=1) (n:=192) (m:=152) (z:=160) (w:=(-2243)) s14533x0_1 s14533x1_2
private theorem p14533x0_1 : Sum (page 14533) 0 32 63351 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14533x1_2 : Sum (page 14533) 32 32 (-51072) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14533x2_3 : Sum (page 14533) 64 32 (-65263) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14533x1_3 : Sum (page 14533) 32 64 (-116335) := join (a:=32) (n:=32) (m:=32) (z:=(-51072)) (w:=(-65263)) p14533x1_2 p14533x2_3
private theorem p14533x0_3 : Sum (page 14533) 0 96 (-52984) := join (a:=0) (n:=32) (m:=64) (z:=63351) (w:=(-116335)) p14533x0_1 p14533x1_3
private theorem p14533x3_4 : Sum (page 14533) 96 32 46248 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14533x4_5 : Sum (page 14533) 128 32 6905 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14533x3_5 : Sum (page 14533) 96 64 53153 := join (a:=96) (n:=32) (m:=32) (z:=46248) (w:=6905) p14533x3_4 p14533x4_5
private theorem p14533x5_6 : Sum (page 14533) 160 32 2281 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14533x6_7 : Sum (page 14533) 192 3 1354 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14533x5_7 : Sum (page 14533) 160 35 3635 := join (a:=160) (n:=32) (m:=3) (z:=2281) (w:=1354) p14533x5_6 p14533x6_7
private theorem p14533x3_7 : Sum (page 14533) 96 99 56788 := join (a:=96) (n:=64) (m:=35) (z:=53153) (w:=3635) p14533x3_5 p14533x5_7
private theorem p14533x0_7 : Sum (page 14533) 0 195 3804 := join (a:=0) (n:=96) (m:=99) (z:=(-52984)) (w:=56788) p14533x0_3 p14533x3_7
private theorem r14533 : Mixed 14533 14534 := rect_one (certify (K:=344) (blocks:=195) (s:=(-2083)) (t:=3804) (by decide +kernel) s14533x0_2 p14533x0_7 (by decide +kernel))
private theorem g14533 : Mixed 14534 14537 := from_sparse (skip_interval (n:=3) (w:=0x201202) (by decide +kernel))
private theorem s14537x0_1 : Sum (candidate 14537) 1 192 224 := checked (by decide +kernel)
private theorem s14537x1_2 : Sum (candidate 14537) 193 152 (-2275) := checked (by decide +kernel)
private theorem s14537x0_2 : Sum (candidate 14537) 1 344 (-2051) := join (a:=1) (n:=192) (m:=152) (z:=224) (w:=(-2275)) s14537x0_1 s14537x1_2
private theorem p14537x0_1 : Sum (page 14537) 0 32 63285 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14537x1_2 : Sum (page 14537) 32 32 (-51026) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14537x2_3 : Sum (page 14537) 64 32 (-65189) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14537x1_3 : Sum (page 14537) 32 64 (-116215) := join (a:=32) (n:=32) (m:=32) (z:=(-51026)) (w:=(-65189)) p14537x1_2 p14537x2_3
private theorem p14537x0_3 : Sum (page 14537) 0 96 (-52930) := join (a:=0) (n:=32) (m:=64) (z:=63285) (w:=(-116215)) p14537x0_1 p14537x1_3
private theorem p14537x3_4 : Sum (page 14537) 96 32 46235 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14537x4_5 : Sum (page 14537) 128 32 6843 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14537x3_5 : Sum (page 14537) 96 64 53078 := join (a:=96) (n:=32) (m:=32) (z:=46235) (w:=6843) p14537x3_4 p14537x4_5
private theorem p14537x5_6 : Sum (page 14537) 160 32 2255 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14537x6_7 : Sum (page 14537) 192 3 1369 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14537x5_7 : Sum (page 14537) 160 35 3624 := join (a:=160) (n:=32) (m:=3) (z:=2255) (w:=1369) p14537x5_6 p14537x6_7
private theorem p14537x3_7 : Sum (page 14537) 96 99 56702 := join (a:=96) (n:=64) (m:=35) (z:=53078) (w:=3624) p14537x3_5 p14537x5_7
private theorem p14537x0_7 : Sum (page 14537) 0 195 3772 := join (a:=0) (n:=96) (m:=99) (z:=(-52930)) (w:=56702) p14537x0_3 p14537x3_7
private theorem r14537 : Mixed 14537 14538 := rect_one (certify (K:=344) (blocks:=195) (s:=(-2051)) (t:=3772) (by decide +kernel) s14537x0_2 p14537x0_7 (by decide +kernel))
private theorem g14537 : Mixed 14538 14543 := from_sparse (skip_interval (n:=5) (w:=0x2018100e02) (by decide +kernel))
private theorem s14543x0_1 : Sum (candidate 14543) 1 192 251 := checked (by decide +kernel)
private theorem s14543x1_2 : Sum (candidate 14543) 193 152 (-2264) := checked (by decide +kernel)
private theorem s14543x0_2 : Sum (candidate 14543) 1 344 (-2013) := join (a:=1) (n:=192) (m:=152) (z:=251) (w:=(-2264)) s14543x0_1 s14543x1_2
private theorem p14543x0_1 : Sum (page 14543) 0 32 63375 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14543x1_2 : Sum (page 14543) 32 32 (-51175) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14543x2_3 : Sum (page 14543) 64 32 (-65209) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14543x1_3 : Sum (page 14543) 32 64 (-116384) := join (a:=32) (n:=32) (m:=32) (z:=(-51175)) (w:=(-65209)) p14543x1_2 p14543x2_3
private theorem p14543x0_3 : Sum (page 14543) 0 96 (-53009) := join (a:=0) (n:=32) (m:=64) (z:=63375) (w:=(-116384)) p14543x0_1 p14543x1_3
private theorem p14543x3_4 : Sum (page 14543) 96 32 46259 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14543x4_5 : Sum (page 14543) 128 32 6864 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14543x3_5 : Sum (page 14543) 96 64 53123 := join (a:=96) (n:=32) (m:=32) (z:=46259) (w:=6864) p14543x3_4 p14543x4_5
private theorem p14543x5_6 : Sum (page 14543) 160 32 2260 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14543x6_7 : Sum (page 14543) 192 3 1360 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14543x5_7 : Sum (page 14543) 160 35 3620 := join (a:=160) (n:=32) (m:=3) (z:=2260) (w:=1360) p14543x5_6 p14543x6_7
private theorem p14543x3_7 : Sum (page 14543) 96 99 56743 := join (a:=96) (n:=64) (m:=35) (z:=53123) (w:=3620) p14543x3_5 p14543x5_7
private theorem p14543x0_7 : Sum (page 14543) 0 195 3734 := join (a:=0) (n:=96) (m:=99) (z:=(-53009)) (w:=56743) p14543x0_3 p14543x3_7
private theorem r14543 : Mixed 14543 14544 := rect_one (certify (K:=344) (blocks:=195) (s:=(-2013)) (t:=3734) (by decide +kernel) s14543x0_2 p14543x0_7 (by decide +kernel))
private theorem g14543 : Mixed 14544 14549 := from_sparse (skip_interval (n:=5) (w:=0x4018080a10) (by decide +kernel))
private theorem s14549x0_1 : Sum (candidate 14549) 1 192 112 := checked (by decide +kernel)
private theorem s14549x1_2 : Sum (candidate 14549) 193 152 (-2187) := checked (by decide +kernel)
private theorem s14549x0_2 : Sum (candidate 14549) 1 344 (-2075) := join (a:=1) (n:=192) (m:=152) (z:=112) (w:=(-2187)) s14549x0_1 s14549x1_2
private theorem p14549x0_1 : Sum (page 14549) 0 32 63299 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14549x1_2 : Sum (page 14549) 32 32 (-50973) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14549x2_3 : Sum (page 14549) 64 32 (-65172) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14549x1_3 : Sum (page 14549) 32 64 (-116145) := join (a:=32) (n:=32) (m:=32) (z:=(-50973)) (w:=(-65172)) p14549x1_2 p14549x2_3
private theorem p14549x0_3 : Sum (page 14549) 0 96 (-52846) := join (a:=0) (n:=32) (m:=64) (z:=63299) (w:=(-116145)) p14549x0_1 p14549x1_3
private theorem p14549x3_4 : Sum (page 14549) 96 32 46246 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14549x4_5 : Sum (page 14549) 128 32 6815 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14549x3_5 : Sum (page 14549) 96 64 53061 := join (a:=96) (n:=32) (m:=32) (z:=46246) (w:=6815) p14549x3_4 p14549x4_5
private theorem p14549x5_6 : Sum (page 14549) 160 32 2238 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14549x6_7 : Sum (page 14549) 192 3 1343 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14549x5_7 : Sum (page 14549) 160 35 3581 := join (a:=160) (n:=32) (m:=3) (z:=2238) (w:=1343) p14549x5_6 p14549x6_7
private theorem p14549x3_7 : Sum (page 14549) 96 99 56642 := join (a:=96) (n:=64) (m:=35) (z:=53061) (w:=3581) p14549x3_5 p14549x5_7
private theorem p14549x0_7 : Sum (page 14549) 0 195 3796 := join (a:=0) (n:=96) (m:=99) (z:=(-52846)) (w:=56642) p14549x0_3 p14549x3_7
private theorem r14549 : Mixed 14549 14550 := rect_one (certify (K:=344) (blocks:=195) (s:=(-2075)) (t:=3796) (by decide +kernel) s14549x0_2 p14549x0_7 (by decide +kernel))
private theorem g14549 : Mixed 14550 14551 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s14551x0_1 : Sum (candidate 14551) 1 192 106 := checked (by decide +kernel)
private theorem s14551x1_2 : Sum (candidate 14551) 193 152 (-2224) := checked (by decide +kernel)
private theorem s14551x0_2 : Sum (candidate 14551) 1 344 (-2118) := join (a:=1) (n:=192) (m:=152) (z:=106) (w:=(-2224)) s14551x0_1 s14551x1_2
private theorem p14551x0_1 : Sum (page 14551) 0 32 63281 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14551x1_2 : Sum (page 14551) 32 32 (-51028) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14551x2_3 : Sum (page 14551) 64 32 (-65127) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14551x1_3 : Sum (page 14551) 32 64 (-116155) := join (a:=32) (n:=32) (m:=32) (z:=(-51028)) (w:=(-65127)) p14551x1_2 p14551x2_3
private theorem p14551x0_3 : Sum (page 14551) 0 96 (-52874) := join (a:=0) (n:=32) (m:=64) (z:=63281) (w:=(-116155)) p14551x0_1 p14551x1_3
private theorem p14551x3_4 : Sum (page 14551) 96 32 46228 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14551x4_5 : Sum (page 14551) 128 32 6903 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14551x3_5 : Sum (page 14551) 96 64 53131 := join (a:=96) (n:=32) (m:=32) (z:=46228) (w:=6903) p14551x3_4 p14551x4_5
private theorem p14551x5_6 : Sum (page 14551) 160 32 2236 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14551x6_7 : Sum (page 14551) 192 3 1346 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14551x5_7 : Sum (page 14551) 160 35 3582 := join (a:=160) (n:=32) (m:=3) (z:=2236) (w:=1346) p14551x5_6 p14551x6_7
private theorem p14551x3_7 : Sum (page 14551) 96 99 56713 := join (a:=96) (n:=64) (m:=35) (z:=53131) (w:=3582) p14551x3_5 p14551x5_7
private theorem p14551x0_7 : Sum (page 14551) 0 195 3839 := join (a:=0) (n:=96) (m:=99) (z:=(-52874)) (w:=56713) p14551x0_3 p14551x3_7
private theorem r14551 : Mixed 14551 14552 := rect_one (certify (K:=344) (blocks:=195) (s:=(-2118)) (t:=3839) (by decide +kernel) s14551x0_2 p14551x0_7 (by decide +kernel))
private theorem g14551 : Mixed 14552 14557 := from_sparse (skip_interval (n:=5) (w:=0x4028083608) (by decide +kernel))
private theorem s14557x0_1 : Sum (candidate 14557) 1 192 72 := checked (by decide +kernel)
private theorem s14557x1_2 : Sum (candidate 14557) 193 152 (-2027) := checked (by decide +kernel)
private theorem s14557x0_2 : Sum (candidate 14557) 1 344 (-1955) := join (a:=1) (n:=192) (m:=152) (z:=72) (w:=(-2027)) s14557x0_1 s14557x1_2
private theorem p14557x0_1 : Sum (page 14557) 0 32 63290 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14557x1_2 : Sum (page 14557) 32 32 (-51004) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14557x2_3 : Sum (page 14557) 64 32 (-65154) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14557x1_3 : Sum (page 14557) 32 64 (-116158) := join (a:=32) (n:=32) (m:=32) (z:=(-51004)) (w:=(-65154)) p14557x1_2 p14557x2_3
private theorem p14557x0_3 : Sum (page 14557) 0 96 (-52868) := join (a:=0) (n:=32) (m:=64) (z:=63290) (w:=(-116158)) p14557x0_1 p14557x1_3
private theorem p14557x3_4 : Sum (page 14557) 96 32 46131 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14557x4_5 : Sum (page 14557) 128 32 6884 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14557x3_5 : Sum (page 14557) 96 64 53015 := join (a:=96) (n:=32) (m:=32) (z:=46131) (w:=6884) p14557x3_4 p14557x4_5
private theorem p14557x5_6 : Sum (page 14557) 160 32 2186 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14557x6_7 : Sum (page 14557) 192 3 1343 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14557x5_7 : Sum (page 14557) 160 35 3529 := join (a:=160) (n:=32) (m:=3) (z:=2186) (w:=1343) p14557x5_6 p14557x6_7
private theorem p14557x3_7 : Sum (page 14557) 96 99 56544 := join (a:=96) (n:=64) (m:=35) (z:=53015) (w:=3529) p14557x3_5 p14557x5_7
private theorem p14557x0_7 : Sum (page 14557) 0 195 3676 := join (a:=0) (n:=96) (m:=99) (z:=(-52868)) (w:=56544) p14557x0_3 p14557x3_7
private theorem r14557 : Mixed 14557 14558 := rect_one (certify (K:=344) (blocks:=195) (s:=(-1955)) (t:=3676) (by decide +kernel) s14557x0_2 p14557x0_7 (by decide +kernel))
private theorem g14557 : Mixed 14558 14561 := from_sparse (skip_interval (n:=3) (w:=0x800602) (by decide +kernel))
private theorem s14561x0_1 : Sum (candidate 14561) 1 192 38 := checked (by decide +kernel)
private theorem s14561x1_2 : Sum (candidate 14561) 193 151 (-2047) := checked (by decide +kernel)
private theorem s14561x0_2 : Sum (candidate 14561) 1 343 (-2009) := join (a:=1) (n:=192) (m:=151) (z:=38) (w:=(-2047)) s14561x0_1 s14561x1_2
private theorem p14561x0_1 : Sum (page 14561) 0 32 63218 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14561x1_2 : Sum (page 14561) 32 32 (-50917) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14561x2_3 : Sum (page 14561) 64 32 (-65095) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14561x1_3 : Sum (page 14561) 32 64 (-116012) := join (a:=32) (n:=32) (m:=32) (z:=(-50917)) (w:=(-65095)) p14561x1_2 p14561x2_3
private theorem p14561x0_3 : Sum (page 14561) 0 96 (-52794) := join (a:=0) (n:=32) (m:=64) (z:=63218) (w:=(-116012)) p14561x0_1 p14561x1_3
private theorem p14561x3_4 : Sum (page 14561) 96 32 46133 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14561x4_5 : Sum (page 14561) 128 32 6891 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14561x3_5 : Sum (page 14561) 96 64 53024 := join (a:=96) (n:=32) (m:=32) (z:=46133) (w:=6891) p14561x3_4 p14561x4_5
private theorem p14561x5_6 : Sum (page 14561) 160 32 2158 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14561x6_7 : Sum (page 14561) 192 3 1337 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14561x5_7 : Sum (page 14561) 160 35 3495 := join (a:=160) (n:=32) (m:=3) (z:=2158) (w:=1337) p14561x5_6 p14561x6_7
private theorem p14561x3_7 : Sum (page 14561) 96 99 56519 := join (a:=96) (n:=64) (m:=35) (z:=53024) (w:=3495) p14561x3_5 p14561x5_7
private theorem p14561x0_7 : Sum (page 14561) 0 195 3725 := join (a:=0) (n:=96) (m:=99) (z:=(-52794)) (w:=56519) p14561x0_3 p14561x3_7
private theorem r14561 : Mixed 14561 14562 := rect_one (certify (K:=343) (blocks:=195) (s:=(-2009)) (t:=3725) (by decide +kernel) s14561x0_2 p14561x0_7 (by decide +kernel))
private theorem g14561 : Mixed 14562 14563 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s14563x0_1 : Sum (candidate 14563) 1 192 18 := checked (by decide +kernel)
private theorem s14563x1_2 : Sum (candidate 14563) 193 151 (-2049) := checked (by decide +kernel)
private theorem s14563x0_2 : Sum (candidate 14563) 1 343 (-2031) := join (a:=1) (n:=192) (m:=151) (z:=18) (w:=(-2049)) s14563x0_1 s14563x1_2
private theorem p14563x0_1 : Sum (page 14563) 0 32 63229 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14563x1_2 : Sum (page 14563) 32 32 (-50955) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14563x2_3 : Sum (page 14563) 64 32 (-65003) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14563x1_3 : Sum (page 14563) 32 64 (-115958) := join (a:=32) (n:=32) (m:=32) (z:=(-50955)) (w:=(-65003)) p14563x1_2 p14563x2_3
private theorem p14563x0_3 : Sum (page 14563) 0 96 (-52729) := join (a:=0) (n:=32) (m:=64) (z:=63229) (w:=(-115958)) p14563x0_1 p14563x1_3
private theorem p14563x3_4 : Sum (page 14563) 96 32 46164 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14563x4_5 : Sum (page 14563) 128 32 6830 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14563x3_5 : Sum (page 14563) 96 64 52994 := join (a:=96) (n:=32) (m:=32) (z:=46164) (w:=6830) p14563x3_4 p14563x4_5
private theorem p14563x5_6 : Sum (page 14563) 160 32 2148 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14563x6_7 : Sum (page 14563) 192 3 1334 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14563x5_7 : Sum (page 14563) 160 35 3482 := join (a:=160) (n:=32) (m:=3) (z:=2148) (w:=1334) p14563x5_6 p14563x6_7
private theorem p14563x3_7 : Sum (page 14563) 96 99 56476 := join (a:=96) (n:=64) (m:=35) (z:=52994) (w:=3482) p14563x3_5 p14563x5_7
private theorem p14563x0_7 : Sum (page 14563) 0 195 3747 := join (a:=0) (n:=96) (m:=99) (z:=(-52729)) (w:=56476) p14563x0_3 p14563x3_7
private theorem r14563 : Mixed 14563 14564 := rect_one (certify (K:=343) (blocks:=195) (s:=(-2031)) (t:=3747) (by decide +kernel) s14563x0_2 p14563x0_7 (by decide +kernel))
private theorem g14563 : Mixed 14564 14591 := from_sparse (skip_interval (n:=27) (w:=0x812040e8080a08018080e041e80806100c8081a04048082208038080604) (by decide +kernel))
private theorem s14591x0_1 : Sum (candidate 14591) 1 192 29 := checked (by decide +kernel)
private theorem s14591x1_2 : Sum (candidate 14591) 193 151 (-2127) := checked (by decide +kernel)
private theorem s14591x0_2 : Sum (candidate 14591) 1 343 (-2098) := join (a:=1) (n:=192) (m:=151) (z:=29) (w:=(-2127)) s14591x0_1 s14591x1_2
private theorem p14591x0_1 : Sum (page 14591) 0 32 63114 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14591x1_2 : Sum (page 14591) 32 32 (-50857) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14591x2_3 : Sum (page 14591) 64 32 (-64957) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14591x1_3 : Sum (page 14591) 32 64 (-115814) := join (a:=32) (n:=32) (m:=32) (z:=(-50857)) (w:=(-64957)) p14591x1_2 p14591x2_3
private theorem p14591x0_3 : Sum (page 14591) 0 96 (-52700) := join (a:=0) (n:=32) (m:=64) (z:=63114) (w:=(-115814)) p14591x0_1 p14591x1_3
private theorem p14591x3_4 : Sum (page 14591) 96 32 46154 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14591x4_5 : Sum (page 14591) 128 32 6843 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14591x3_5 : Sum (page 14591) 96 64 52997 := join (a:=96) (n:=32) (m:=32) (z:=46154) (w:=6843) p14591x3_4 p14591x4_5
private theorem p14591x5_6 : Sum (page 14591) 160 32 2177 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14591x6_7 : Sum (page 14591) 192 3 1340 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14591x5_7 : Sum (page 14591) 160 35 3517 := join (a:=160) (n:=32) (m:=3) (z:=2177) (w:=1340) p14591x5_6 p14591x6_7
private theorem p14591x3_7 : Sum (page 14591) 96 99 56514 := join (a:=96) (n:=64) (m:=35) (z:=52997) (w:=3517) p14591x3_5 p14591x5_7
private theorem p14591x0_7 : Sum (page 14591) 0 195 3814 := join (a:=0) (n:=96) (m:=99) (z:=(-52700)) (w:=56514) p14591x0_3 p14591x3_7
private theorem r14591 : Mixed 14591 14592 := rect_one (certify (K:=343) (blocks:=195) (s:=(-2098)) (t:=3814) (by decide +kernel) s14591x0_2 p14591x0_7 (by decide +kernel))
private theorem g14591 : Mixed 14592 14593 := from_sparse (skip_interval (n:=1) (w:=0x39) (by decide +kernel))
private theorem s14593x0_1 : Sum (candidate 14593) 1 192 53 := checked (by decide +kernel)
private theorem s14593x1_2 : Sum (candidate 14593) 193 151 (-2182) := checked (by decide +kernel)
private theorem s14593x0_2 : Sum (candidate 14593) 1 343 (-2129) := join (a:=1) (n:=192) (m:=151) (z:=53) (w:=(-2182)) s14593x0_1 s14593x1_2
private theorem p14593x0_1 : Sum (page 14593) 0 32 63153 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14593x1_2 : Sum (page 14593) 32 32 (-50836) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14593x2_3 : Sum (page 14593) 64 32 (-64904) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14593x1_3 : Sum (page 14593) 32 64 (-115740) := join (a:=32) (n:=32) (m:=32) (z:=(-50836)) (w:=(-64904)) p14593x1_2 p14593x2_3
private theorem p14593x0_3 : Sum (page 14593) 0 96 (-52587) := join (a:=0) (n:=32) (m:=64) (z:=63153) (w:=(-115740)) p14593x0_1 p14593x1_3
private theorem p14593x3_4 : Sum (page 14593) 96 32 46122 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14593x4_5 : Sum (page 14593) 128 32 6820 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14593x3_5 : Sum (page 14593) 96 64 52942 := join (a:=96) (n:=32) (m:=32) (z:=46122) (w:=6820) p14593x3_4 p14593x4_5
private theorem p14593x5_6 : Sum (page 14593) 160 32 2151 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14593x6_7 : Sum (page 14593) 192 3 1339 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14593x5_7 : Sum (page 14593) 160 35 3490 := join (a:=160) (n:=32) (m:=3) (z:=2151) (w:=1339) p14593x5_6 p14593x6_7
private theorem p14593x3_7 : Sum (page 14593) 96 99 56432 := join (a:=96) (n:=64) (m:=35) (z:=52942) (w:=3490) p14593x3_5 p14593x5_7
private theorem p14593x0_7 : Sum (page 14593) 0 195 3845 := join (a:=0) (n:=96) (m:=99) (z:=(-52587)) (w:=56432) p14593x0_3 p14593x3_7
private theorem r14593 : Mixed 14593 14594 := rect_one (certify (K:=343) (blocks:=195) (s:=(-2129)) (t:=3845) (by decide +kernel) s14593x0_2 p14593x0_7 (by decide +kernel))
private theorem g14593 : Mixed 14594 14621 := from_sparse (skip_interval (n:=27) (w:=0x100602178200a02018102602038403602028102202018201a02058100602) (by decide +kernel))
private theorem s14621x0_1 : Sum (candidate 14621) 1 192 (-166) := checked (by decide +kernel)
private theorem s14621x1_2 : Sum (candidate 14621) 193 152 (-1932) := checked (by decide +kernel)
private theorem s14621x0_2 : Sum (candidate 14621) 1 344 (-2098) := join (a:=1) (n:=192) (m:=152) (z:=(-166)) (w:=(-1932)) s14621x0_1 s14621x1_2
private theorem p14621x0_1 : Sum (page 14621) 0 32 63009 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14621x1_2 : Sum (page 14621) 32 32 (-50723) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14621x2_3 : Sum (page 14621) 64 32 (-64906) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14621x1_3 : Sum (page 14621) 32 64 (-115629) := join (a:=32) (n:=32) (m:=32) (z:=(-50723)) (w:=(-64906)) p14621x1_2 p14621x2_3
private theorem p14621x0_3 : Sum (page 14621) 0 96 (-52620) := join (a:=0) (n:=32) (m:=64) (z:=63009) (w:=(-115629)) p14621x0_1 p14621x1_3
private theorem p14621x3_4 : Sum (page 14621) 96 32 45973 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14621x4_5 : Sum (page 14621) 128 32 6841 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14621x3_5 : Sum (page 14621) 96 64 52814 := join (a:=96) (n:=32) (m:=32) (z:=45973) (w:=6841) p14621x3_4 p14621x4_5
private theorem p14621x5_6 : Sum (page 14621) 160 32 2246 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14621x6_7 : Sum (page 14621) 192 2 (-4813) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14621x5_7 : Sum (page 14621) 160 34 (-2567) := join (a:=160) (n:=32) (m:=2) (z:=2246) (w:=(-4813)) p14621x5_6 p14621x6_7
private theorem p14621x3_7 : Sum (page 14621) 96 98 50247 := join (a:=96) (n:=64) (m:=34) (z:=52814) (w:=(-2567)) p14621x3_5 p14621x5_7
private theorem p14621x0_7 : Sum (page 14621) 0 194 (-2373) := join (a:=0) (n:=96) (m:=98) (z:=(-52620)) (w:=50247) p14621x0_3 p14621x3_7
private theorem r14621 : Mixed 14621 14622 := rect_one (certify (K:=344) (blocks:=194) (s:=(-2098)) (t:=(-2373)) (by decide +kernel) s14621x0_2 p14621x0_7 (by decide +kernel))
private theorem g14621 : Mixed 14622 14627 := from_sparse (skip_interval (n:=5) (w:=0x2048800e02) (by decide +kernel))
private theorem s14627x0_1 : Sum (candidate 14627) 1 192 (-196) := checked (by decide +kernel)
private theorem s14627x1_2 : Sum (candidate 14627) 193 152 (-1941) := checked (by decide +kernel)
private theorem s14627x0_2 : Sum (candidate 14627) 1 344 (-2137) := join (a:=1) (n:=192) (m:=152) (z:=(-196)) (w:=(-1941)) s14627x0_1 s14627x1_2
private theorem p14627x0_1 : Sum (page 14627) 0 32 62962 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14627x1_2 : Sum (page 14627) 32 32 (-50724) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14627x2_3 : Sum (page 14627) 64 32 (-64778) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14627x1_3 : Sum (page 14627) 32 64 (-115502) := join (a:=32) (n:=32) (m:=32) (z:=(-50724)) (w:=(-64778)) p14627x1_2 p14627x2_3
private theorem p14627x0_3 : Sum (page 14627) 0 96 (-52540) := join (a:=0) (n:=32) (m:=64) (z:=62962) (w:=(-115502)) p14627x0_1 p14627x1_3
private theorem p14627x3_4 : Sum (page 14627) 96 32 45965 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14627x4_5 : Sum (page 14627) 128 32 6819 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14627x3_5 : Sum (page 14627) 96 64 52784 := join (a:=96) (n:=32) (m:=32) (z:=45965) (w:=6819) p14627x3_4 p14627x4_5
private theorem p14627x5_6 : Sum (page 14627) 160 32 2219 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14627x6_7 : Sum (page 14627) 192 2 (-4797) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14627x5_7 : Sum (page 14627) 160 34 (-2578) := join (a:=160) (n:=32) (m:=2) (z:=2219) (w:=(-4797)) p14627x5_6 p14627x6_7
private theorem p14627x3_7 : Sum (page 14627) 96 98 50206 := join (a:=96) (n:=64) (m:=34) (z:=52784) (w:=(-2578)) p14627x3_5 p14627x5_7
private theorem p14627x0_7 : Sum (page 14627) 0 194 (-2334) := join (a:=0) (n:=96) (m:=98) (z:=(-52540)) (w:=50206) p14627x0_3 p14627x3_7
private theorem r14627 : Mixed 14627 14628 := rect_one (certify (K:=344) (blocks:=194) (s:=(-2137)) (t:=(-2334)) (by decide +kernel) s14627x0_2 p14627x0_7 (by decide +kernel))
private theorem g14627 : Mixed 14628 14629 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s14629x0_1 : Sum (candidate 14629) 1 192 (-135) := checked (by decide +kernel)
private theorem s14629x1_2 : Sum (candidate 14629) 193 152 (-1885) := checked (by decide +kernel)
private theorem s14629x0_2 : Sum (candidate 14629) 1 344 (-2020) := join (a:=1) (n:=192) (m:=152) (z:=(-135)) (w:=(-1885)) s14629x0_1 s14629x1_2
private theorem p14629x0_1 : Sum (page 14629) 0 32 62992 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14629x1_2 : Sum (page 14629) 32 32 (-50726) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14629x2_3 : Sum (page 14629) 64 32 (-64792) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14629x1_3 : Sum (page 14629) 32 64 (-115518) := join (a:=32) (n:=32) (m:=32) (z:=(-50726)) (w:=(-64792)) p14629x1_2 p14629x2_3
private theorem p14629x0_3 : Sum (page 14629) 0 96 (-52526) := join (a:=0) (n:=32) (m:=64) (z:=62992) (w:=(-115518)) p14629x0_1 p14629x1_3
private theorem p14629x3_4 : Sum (page 14629) 96 32 45914 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14629x4_5 : Sum (page 14629) 128 32 6803 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14629x3_5 : Sum (page 14629) 96 64 52717 := join (a:=96) (n:=32) (m:=32) (z:=45914) (w:=6803) p14629x3_4 p14629x4_5
private theorem p14629x5_6 : Sum (page 14629) 160 32 2148 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14629x6_7 : Sum (page 14629) 192 2 (-4790) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14629x5_7 : Sum (page 14629) 160 34 (-2642) := join (a:=160) (n:=32) (m:=2) (z:=2148) (w:=(-4790)) p14629x5_6 p14629x6_7
private theorem p14629x3_7 : Sum (page 14629) 96 98 50075 := join (a:=96) (n:=64) (m:=34) (z:=52717) (w:=(-2642)) p14629x3_5 p14629x5_7
private theorem p14629x0_7 : Sum (page 14629) 0 194 (-2451) := join (a:=0) (n:=96) (m:=98) (z:=(-52526)) (w:=50075) p14629x0_3 p14629x3_7
private theorem r14629 : Mixed 14629 14630 := rect_one (certify (K:=344) (blocks:=194) (s:=(-2020)) (t:=(-2451)) (by decide +kernel) s14629x0_2 p14629x0_7 (by decide +kernel))
private theorem g14629 : Mixed 14630 14633 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s14633x0_1 : Sum (candidate 14633) 1 192 78 := checked (by decide +kernel)
private theorem s14633x1_2 : Sum (candidate 14633) 193 152 (-2062) := checked (by decide +kernel)
private theorem s14633x0_2 : Sum (candidate 14633) 1 344 (-1984) := join (a:=1) (n:=192) (m:=152) (z:=78) (w:=(-2062)) s14633x0_1 s14633x1_2
private theorem p14633x0_1 : Sum (page 14633) 0 32 62933 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14633x1_2 : Sum (page 14633) 32 32 (-50772) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14633x2_3 : Sum (page 14633) 64 32 (-64693) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14633x1_3 : Sum (page 14633) 32 64 (-115465) := join (a:=32) (n:=32) (m:=32) (z:=(-50772)) (w:=(-64693)) p14633x1_2 p14633x2_3
private theorem p14633x0_3 : Sum (page 14633) 0 96 (-52532) := join (a:=0) (n:=32) (m:=64) (z:=62933) (w:=(-115465)) p14633x0_1 p14633x1_3
private theorem p14633x3_4 : Sum (page 14633) 96 32 45951 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14633x4_5 : Sum (page 14633) 128 32 6784 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14633x3_5 : Sum (page 14633) 96 64 52735 := join (a:=96) (n:=32) (m:=32) (z:=45951) (w:=6784) p14633x3_4 p14633x4_5
private theorem p14633x5_6 : Sum (page 14633) 160 32 2126 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14633x6_7 : Sum (page 14633) 192 2 (-4816) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14633x5_7 : Sum (page 14633) 160 34 (-2690) := join (a:=160) (n:=32) (m:=2) (z:=2126) (w:=(-4816)) p14633x5_6 p14633x6_7
private theorem p14633x3_7 : Sum (page 14633) 96 98 50045 := join (a:=96) (n:=64) (m:=34) (z:=52735) (w:=(-2690)) p14633x3_5 p14633x5_7
private theorem p14633x0_7 : Sum (page 14633) 0 194 (-2487) := join (a:=0) (n:=96) (m:=98) (z:=(-52532)) (w:=50045) p14633x0_3 p14633x3_7
private theorem r14633 : Mixed 14633 14634 := rect_one (certify (K:=344) (blocks:=194) (s:=(-1984)) (t:=(-2487)) (by decide +kernel) s14633x0_2 p14633x0_7 (by decide +kernel))
private theorem g14633 : Mixed 14634 14639 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s14639x0_1 : Sum (candidate 14639) 1 192 (-102) := checked (by decide +kernel)
private theorem s14639x1_2 : Sum (candidate 14639) 193 151 (-1992) := checked (by decide +kernel)
private theorem s14639x0_2 : Sum (candidate 14639) 1 343 (-2094) := join (a:=1) (n:=192) (m:=151) (z:=(-102)) (w:=(-1992)) s14639x0_1 s14639x1_2
private theorem p14639x0_1 : Sum (page 14639) 0 32 62912 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14639x1_2 : Sum (page 14639) 32 32 (-50642) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14639x2_3 : Sum (page 14639) 64 32 (-64832) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14639x1_3 : Sum (page 14639) 32 64 (-115474) := join (a:=32) (n:=32) (m:=32) (z:=(-50642)) (w:=(-64832)) p14639x1_2 p14639x2_3
private theorem p14639x0_3 : Sum (page 14639) 0 96 (-52562) := join (a:=0) (n:=32) (m:=64) (z:=62912) (w:=(-115474)) p14639x0_1 p14639x1_3
private theorem p14639x3_4 : Sum (page 14639) 96 32 45932 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14639x4_5 : Sum (page 14639) 128 32 6833 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14639x3_5 : Sum (page 14639) 96 64 52765 := join (a:=96) (n:=32) (m:=32) (z:=45932) (w:=6833) p14639x3_4 p14639x4_5
private theorem p14639x5_6 : Sum (page 14639) 160 32 2234 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14639x6_7 : Sum (page 14639) 192 2 (-4801) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14639x5_7 : Sum (page 14639) 160 34 (-2567) := join (a:=160) (n:=32) (m:=2) (z:=2234) (w:=(-4801)) p14639x5_6 p14639x6_7
private theorem p14639x3_7 : Sum (page 14639) 96 98 50198 := join (a:=96) (n:=64) (m:=34) (z:=52765) (w:=(-2567)) p14639x3_5 p14639x5_7
private theorem p14639x0_7 : Sum (page 14639) 0 194 (-2364) := join (a:=0) (n:=96) (m:=98) (z:=(-52562)) (w:=50198) p14639x0_3 p14639x3_7
private theorem r14639 : Mixed 14639 14640 := rect_one (certify (K:=343) (blocks:=194) (s:=(-2094)) (t:=(-2364)) (by decide +kernel) s14639x0_2 p14639x0_7 (by decide +kernel))
private theorem g14639 : Mixed 14640 14641 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s14641x0_1 : Sum (candidate 14641) 1 192 (-166) := checked (by decide +kernel)
private theorem s14641x1_2 : Sum (candidate 14641) 193 151 (-1953) := checked (by decide +kernel)
private theorem s14641x0_2 : Sum (candidate 14641) 1 343 (-2119) := join (a:=1) (n:=192) (m:=151) (z:=(-166)) (w:=(-1953)) s14641x0_1 s14641x1_2
private theorem p14641x0_1 : Sum (page 14641) 0 32 62942 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14641x1_2 : Sum (page 14641) 32 32 (-50660) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14641x2_3 : Sum (page 14641) 64 32 (-64765) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14641x1_3 : Sum (page 14641) 32 64 (-115425) := join (a:=32) (n:=32) (m:=32) (z:=(-50660)) (w:=(-64765)) p14641x1_2 p14641x2_3
private theorem p14641x0_3 : Sum (page 14641) 0 96 (-52483) := join (a:=0) (n:=32) (m:=64) (z:=62942) (w:=(-115425)) p14641x0_1 p14641x1_3
private theorem p14641x3_4 : Sum (page 14641) 96 32 45954 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14641x4_5 : Sum (page 14641) 128 32 6779 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14641x3_5 : Sum (page 14641) 96 64 52733 := join (a:=96) (n:=32) (m:=32) (z:=45954) (w:=6779) p14641x3_4 p14641x4_5
private theorem p14641x5_6 : Sum (page 14641) 160 32 2224 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14641x6_7 : Sum (page 14641) 192 2 (-4813) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14641x5_7 : Sum (page 14641) 160 34 (-2589) := join (a:=160) (n:=32) (m:=2) (z:=2224) (w:=(-4813)) p14641x5_6 p14641x6_7
private theorem p14641x3_7 : Sum (page 14641) 96 98 50144 := join (a:=96) (n:=64) (m:=34) (z:=52733) (w:=(-2589)) p14641x3_5 p14641x5_7
private theorem p14641x0_7 : Sum (page 14641) 0 194 (-2339) := join (a:=0) (n:=96) (m:=98) (z:=(-52483)) (w:=50144) p14641x0_3 p14641x3_7
private theorem r14641 : Mixed 14641 14642 := rect_one (certify (K:=343) (blocks:=194) (s:=(-2119)) (t:=(-2339)) (by decide +kernel) s14641x0_2 p14641x0_7 (by decide +kernel))
private theorem g14641 : Mixed 14642 14653 := from_sparse (skip_interval (n:=11) (w:=0x10620201820c202028101202) (by decide +kernel))
private theorem s14653x0_1 : Sum (candidate 14653) 1 192 (-200) := checked (by decide +kernel)
private theorem s14653x1_2 : Sum (candidate 14653) 193 151 (-1903) := checked (by decide +kernel)
private theorem s14653x0_2 : Sum (candidate 14653) 1 343 (-2103) := join (a:=1) (n:=192) (m:=151) (z:=(-200)) (w:=(-1903)) s14653x0_1 s14653x1_2
private theorem p14653x0_1 : Sum (page 14653) 0 32 62812 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14653x1_2 : Sum (page 14653) 32 32 (-50646) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14653x2_3 : Sum (page 14653) 64 32 (-64654) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14653x1_3 : Sum (page 14653) 32 64 (-115300) := join (a:=32) (n:=32) (m:=32) (z:=(-50646)) (w:=(-64654)) p14653x1_2 p14653x2_3
private theorem p14653x0_3 : Sum (page 14653) 0 96 (-52488) := join (a:=0) (n:=32) (m:=64) (z:=62812) (w:=(-115300)) p14653x0_1 p14653x1_3
private theorem p14653x3_4 : Sum (page 14653) 96 32 45871 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14653x4_5 : Sum (page 14653) 128 32 6842 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14653x3_5 : Sum (page 14653) 96 64 52713 := join (a:=96) (n:=32) (m:=32) (z:=45871) (w:=6842) p14653x3_4 p14653x4_5
private theorem p14653x5_6 : Sum (page 14653) 160 32 2215 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14653x6_7 : Sum (page 14653) 192 2 (-4795) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14653x5_7 : Sum (page 14653) 160 34 (-2580) := join (a:=160) (n:=32) (m:=2) (z:=2215) (w:=(-4795)) p14653x5_6 p14653x6_7
private theorem p14653x3_7 : Sum (page 14653) 96 98 50133 := join (a:=96) (n:=64) (m:=34) (z:=52713) (w:=(-2580)) p14653x3_5 p14653x5_7
private theorem p14653x0_7 : Sum (page 14653) 0 194 (-2355) := join (a:=0) (n:=96) (m:=98) (z:=(-52488)) (w:=50133) p14653x0_3 p14653x3_7
private theorem r14653 : Mixed 14653 14654 := rect_one (certify (K:=343) (blocks:=194) (s:=(-2103)) (t:=(-2355)) (by decide +kernel) s14653x0_2 p14653x0_7 (by decide +kernel))
private theorem g14653 : Mixed 14654 14657 := from_sparse (skip_interval (n:=3) (w:=0x1000602) (by decide +kernel))
private theorem s14657x0_1 : Sum (candidate 14657) 1 192 (-274) := checked (by decide +kernel)
private theorem s14657x1_2 : Sum (candidate 14657) 193 151 (-1814) := checked (by decide +kernel)
private theorem s14657x0_2 : Sum (candidate 14657) 1 343 (-2088) := join (a:=1) (n:=192) (m:=151) (z:=(-274)) (w:=(-1814)) s14657x0_1 s14657x1_2
private theorem p14657x0_1 : Sum (page 14657) 0 32 62838 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14657x1_2 : Sum (page 14657) 32 32 (-50621) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14657x2_3 : Sum (page 14657) 64 32 (-64721) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14657x1_3 : Sum (page 14657) 32 64 (-115342) := join (a:=32) (n:=32) (m:=32) (z:=(-50621)) (w:=(-64721)) p14657x1_2 p14657x2_3
private theorem p14657x0_3 : Sum (page 14657) 0 96 (-52504) := join (a:=0) (n:=32) (m:=64) (z:=62838) (w:=(-115342)) p14657x0_1 p14657x1_3
private theorem p14657x3_4 : Sum (page 14657) 96 32 45879 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14657x4_5 : Sum (page 14657) 128 32 6804 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14657x3_5 : Sum (page 14657) 96 64 52683 := join (a:=96) (n:=32) (m:=32) (z:=45879) (w:=6804) p14657x3_4 p14657x4_5
private theorem p14657x5_6 : Sum (page 14657) 160 32 2252 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14657x6_7 : Sum (page 14657) 192 2 (-4801) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14657x5_7 : Sum (page 14657) 160 34 (-2549) := join (a:=160) (n:=32) (m:=2) (z:=2252) (w:=(-4801)) p14657x5_6 p14657x6_7
private theorem p14657x3_7 : Sum (page 14657) 96 98 50134 := join (a:=96) (n:=64) (m:=34) (z:=52683) (w:=(-2549)) p14657x3_5 p14657x5_7
private theorem p14657x0_7 : Sum (page 14657) 0 194 (-2370) := join (a:=0) (n:=96) (m:=98) (z:=(-52504)) (w:=50134) p14657x0_3 p14657x3_7
private theorem r14657 : Mixed 14657 14658 := rect_one (certify (K:=343) (blocks:=194) (s:=(-2088)) (t:=(-2370)) (by decide +kernel) s14657x0_2 p14657x0_7 (by decide +kernel))
private theorem g14657 : Mixed 14658 14669 := from_sparse (skip_interval (n:=11) (w:=0x10060202820160228810d602) (by decide +kernel))
private theorem s14669x0_1 : Sum (candidate 14669) 1 192 (-252) := checked (by decide +kernel)
private theorem s14669x1_2 : Sum (candidate 14669) 193 151 (-1762) := checked (by decide +kernel)
private theorem s14669x0_2 : Sum (candidate 14669) 1 343 (-2014) := join (a:=1) (n:=192) (m:=151) (z:=(-252)) (w:=(-1762)) s14669x0_1 s14669x1_2
private theorem p14669x0_1 : Sum (page 14669) 0 32 62794 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14669x1_2 : Sum (page 14669) 32 32 (-50546) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14669x2_3 : Sum (page 14669) 64 32 (-64633) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14669x1_3 : Sum (page 14669) 32 64 (-115179) := join (a:=32) (n:=32) (m:=32) (z:=(-50546)) (w:=(-64633)) p14669x1_2 p14669x2_3
private theorem p14669x0_3 : Sum (page 14669) 0 96 (-52385) := join (a:=0) (n:=32) (m:=64) (z:=62794) (w:=(-115179)) p14669x0_1 p14669x1_3
private theorem p14669x3_4 : Sum (page 14669) 96 32 45787 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14669x4_5 : Sum (page 14669) 128 32 6814 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14669x3_5 : Sum (page 14669) 96 64 52601 := join (a:=96) (n:=32) (m:=32) (z:=45787) (w:=6814) p14669x3_4 p14669x4_5
private theorem p14669x5_6 : Sum (page 14669) 160 32 2123 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14669x6_7 : Sum (page 14669) 192 2 (-4783) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p14669x5_7 : Sum (page 14669) 160 34 (-2660) := join (a:=160) (n:=32) (m:=2) (z:=2123) (w:=(-4783)) p14669x5_6 p14669x6_7
private theorem p14669x3_7 : Sum (page 14669) 96 98 49941 := join (a:=96) (n:=64) (m:=34) (z:=52601) (w:=(-2660)) p14669x3_5 p14669x5_7
private theorem p14669x0_7 : Sum (page 14669) 0 194 (-2444) := join (a:=0) (n:=96) (m:=98) (z:=(-52385)) (w:=49941) p14669x0_3 p14669x3_7
private theorem r14669 : Mixed 14669 14670 := rect_one (certify (K:=343) (blocks:=194) (s:=(-2014)) (t:=(-2444)) (by decide +kernel) s14669x0_2 p14669x0_7 (by decide +kernel))
private theorem g14669 : Mixed 14670 14683 := from_sparse (skip_interval (n:=13) (w:=0x21a8201202068103202018402202) (by decide +kernel))
private theorem h0_1 : Mixed 14221 14222 := r14221
private theorem h1_2 : Mixed 14222 14243 := g14221
private theorem h2_3 : Mixed 14243 14244 := r14243
private theorem h1_3 : Mixed 14222 14244 := mixed_join (b:=14243) h1_2 h2_3
private theorem h0_3 : Mixed 14221 14244 := mixed_join (b:=14222) h0_1 h1_3
private theorem h3_4 : Mixed 14244 14249 := g14243
private theorem h4_5 : Mixed 14249 14250 := r14249
private theorem h5_6 : Mixed 14250 14251 := g14249
private theorem h4_6 : Mixed 14249 14251 := mixed_join (b:=14250) h4_5 h5_6
private theorem h3_6 : Mixed 14244 14251 := mixed_join (b:=14249) h3_4 h4_6
private theorem h0_6 : Mixed 14221 14251 := mixed_join (b:=14244) h0_3 h3_6
private theorem h6_7 : Mixed 14251 14252 := r14251
private theorem h7_8 : Mixed 14252 14281 := g14251
private theorem h8_9 : Mixed 14281 14282 := r14281
private theorem h7_9 : Mixed 14252 14282 := mixed_join (b:=14281) h7_8 h8_9
private theorem h6_9 : Mixed 14251 14282 := mixed_join (b:=14252) h6_7 h7_9
private theorem h9_10 : Mixed 14282 14293 := g14281
private theorem h10_11 : Mixed 14293 14294 := r14293
private theorem h11_12 : Mixed 14294 14303 := g14293
private theorem h10_12 : Mixed 14293 14303 := mixed_join (b:=14294) h10_11 h11_12
private theorem h9_12 : Mixed 14282 14303 := mixed_join (b:=14293) h9_10 h10_12
private theorem h6_12 : Mixed 14251 14303 := mixed_join (b:=14282) h6_9 h9_12
private theorem h0_12 : Mixed 14221 14303 := mixed_join (b:=14251) h0_6 h6_12
private theorem h12_13 : Mixed 14303 14304 := r14303
private theorem h13_14 : Mixed 14304 14321 := g14303
private theorem h14_15 : Mixed 14321 14322 := r14321
private theorem h13_15 : Mixed 14304 14322 := mixed_join (b:=14321) h13_14 h14_15
private theorem h12_15 : Mixed 14303 14322 := mixed_join (b:=14304) h12_13 h13_15
private theorem h15_16 : Mixed 14322 14323 := g14321
private theorem h16_17 : Mixed 14323 14324 := r14323
private theorem h17_18 : Mixed 14324 14327 := g14323
private theorem h16_18 : Mixed 14323 14327 := mixed_join (b:=14324) h16_17 h17_18
private theorem h15_18 : Mixed 14322 14327 := mixed_join (b:=14323) h15_16 h16_18
private theorem h12_18 : Mixed 14303 14327 := mixed_join (b:=14322) h12_15 h15_18
private theorem h18_19 : Mixed 14327 14328 := r14327
private theorem h19_20 : Mixed 14328 14341 := g14327
private theorem h20_21 : Mixed 14341 14342 := r14341
private theorem h19_21 : Mixed 14328 14342 := mixed_join (b:=14341) h19_20 h20_21
private theorem h18_21 : Mixed 14327 14342 := mixed_join (b:=14328) h18_19 h19_21
private theorem h21_22 : Mixed 14342 14347 := g14341
private theorem h22_23 : Mixed 14347 14348 := r14347
private theorem h23_24 : Mixed 14348 14369 := g14347
private theorem h22_24 : Mixed 14347 14369 := mixed_join (b:=14348) h22_23 h23_24
private theorem h21_24 : Mixed 14342 14369 := mixed_join (b:=14347) h21_22 h22_24
private theorem h18_24 : Mixed 14327 14369 := mixed_join (b:=14342) h18_21 h21_24
private theorem h12_24 : Mixed 14303 14369 := mixed_join (b:=14327) h12_18 h18_24
private theorem h0_24 : Mixed 14221 14369 := mixed_join (b:=14303) h0_12 h12_24
private theorem h24_25 : Mixed 14369 14370 := r14369
private theorem h25_26 : Mixed 14370 14387 := g14369
private theorem h26_27 : Mixed 14387 14388 := r14387
private theorem h25_27 : Mixed 14370 14388 := mixed_join (b:=14387) h25_26 h26_27
private theorem h24_27 : Mixed 14369 14388 := mixed_join (b:=14370) h24_25 h25_27
private theorem h27_28 : Mixed 14388 14389 := g14387
private theorem h28_29 : Mixed 14389 14390 := r14389
private theorem h29_30 : Mixed 14390 14401 := g14389
private theorem h28_30 : Mixed 14389 14401 := mixed_join (b:=14390) h28_29 h29_30
private theorem h27_30 : Mixed 14388 14401 := mixed_join (b:=14389) h27_28 h28_30
private theorem h24_30 : Mixed 14369 14401 := mixed_join (b:=14388) h24_27 h27_30
private theorem h30_31 : Mixed 14401 14402 := r14401
private theorem h31_32 : Mixed 14402 14407 := g14401
private theorem h32_33 : Mixed 14407 14408 := r14407
private theorem h31_33 : Mixed 14402 14408 := mixed_join (b:=14407) h31_32 h32_33
private theorem h30_33 : Mixed 14401 14408 := mixed_join (b:=14402) h30_31 h31_33
private theorem h33_34 : Mixed 14408 14411 := g14407
private theorem h34_35 : Mixed 14411 14412 := r14411
private theorem h35_36 : Mixed 14412 14419 := g14411
private theorem h34_36 : Mixed 14411 14419 := mixed_join (b:=14412) h34_35 h35_36
private theorem h33_36 : Mixed 14408 14419 := mixed_join (b:=14411) h33_34 h34_36
private theorem h30_36 : Mixed 14401 14419 := mixed_join (b:=14408) h30_33 h33_36
private theorem h24_36 : Mixed 14369 14419 := mixed_join (b:=14401) h24_30 h30_36
private theorem h36_37 : Mixed 14419 14420 := r14419
private theorem h37_38 : Mixed 14420 14423 := g14419
private theorem h38_39 : Mixed 14423 14424 := r14423
private theorem h37_39 : Mixed 14420 14424 := mixed_join (b:=14423) h37_38 h38_39
private theorem h36_39 : Mixed 14419 14424 := mixed_join (b:=14420) h36_37 h37_39
private theorem h39_40 : Mixed 14424 14431 := g14423
private theorem h40_41 : Mixed 14431 14432 := r14431
private theorem h41_42 : Mixed 14432 14437 := g14431
private theorem h40_42 : Mixed 14431 14437 := mixed_join (b:=14432) h40_41 h41_42
private theorem h39_42 : Mixed 14424 14437 := mixed_join (b:=14431) h39_40 h40_42
private theorem h36_42 : Mixed 14419 14437 := mixed_join (b:=14424) h36_39 h39_42
private theorem h42_43 : Mixed 14437 14438 := r14437
private theorem h43_44 : Mixed 14438 14447 := g14437
private theorem h44_45 : Mixed 14447 14448 := r14447
private theorem h43_45 : Mixed 14438 14448 := mixed_join (b:=14447) h43_44 h44_45
private theorem h42_45 : Mixed 14437 14448 := mixed_join (b:=14438) h42_43 h43_45
private theorem h45_46 : Mixed 14448 14449 := g14447
private theorem h46_47 : Mixed 14449 14450 := r14449
private theorem h47_48 : Mixed 14450 14461 := g14449
private theorem h46_48 : Mixed 14449 14461 := mixed_join (b:=14450) h46_47 h47_48
private theorem h45_48 : Mixed 14448 14461 := mixed_join (b:=14449) h45_46 h46_48
private theorem h42_48 : Mixed 14437 14461 := mixed_join (b:=14448) h42_45 h45_48
private theorem h36_48 : Mixed 14419 14461 := mixed_join (b:=14437) h36_42 h42_48
private theorem h24_48 : Mixed 14369 14461 := mixed_join (b:=14419) h24_36 h36_48
private theorem h0_48 : Mixed 14221 14461 := mixed_join (b:=14369) h0_24 h24_48
private theorem h48_49 : Mixed 14461 14462 := r14461
private theorem h49_50 : Mixed 14462 14479 := g14461
private theorem h50_51 : Mixed 14479 14480 := r14479
private theorem h49_51 : Mixed 14462 14480 := mixed_join (b:=14479) h49_50 h50_51
private theorem h48_51 : Mixed 14461 14480 := mixed_join (b:=14462) h48_49 h49_51
private theorem h51_52 : Mixed 14480 14489 := g14479
private theorem h52_53 : Mixed 14489 14490 := r14489
private theorem h53_54 : Mixed 14490 14503 := g14489
private theorem h52_54 : Mixed 14489 14503 := mixed_join (b:=14490) h52_53 h53_54
private theorem h51_54 : Mixed 14480 14503 := mixed_join (b:=14489) h51_52 h52_54
private theorem h48_54 : Mixed 14461 14503 := mixed_join (b:=14480) h48_51 h51_54
private theorem h54_55 : Mixed 14503 14504 := r14503
private theorem h55_56 : Mixed 14504 14519 := g14503
private theorem h56_57 : Mixed 14519 14520 := r14519
private theorem h55_57 : Mixed 14504 14520 := mixed_join (b:=14519) h55_56 h56_57
private theorem h54_57 : Mixed 14503 14520 := mixed_join (b:=14504) h54_55 h55_57
private theorem h57_58 : Mixed 14520 14533 := g14519
private theorem h58_59 : Mixed 14533 14534 := r14533
private theorem h59_60 : Mixed 14534 14537 := g14533
private theorem h58_60 : Mixed 14533 14537 := mixed_join (b:=14534) h58_59 h59_60
private theorem h57_60 : Mixed 14520 14537 := mixed_join (b:=14533) h57_58 h58_60
private theorem h54_60 : Mixed 14503 14537 := mixed_join (b:=14520) h54_57 h57_60
private theorem h48_60 : Mixed 14461 14537 := mixed_join (b:=14503) h48_54 h54_60
private theorem h60_61 : Mixed 14537 14538 := r14537
private theorem h61_62 : Mixed 14538 14543 := g14537
private theorem h62_63 : Mixed 14543 14544 := r14543
private theorem h61_63 : Mixed 14538 14544 := mixed_join (b:=14543) h61_62 h62_63
private theorem h60_63 : Mixed 14537 14544 := mixed_join (b:=14538) h60_61 h61_63
private theorem h63_64 : Mixed 14544 14549 := g14543
private theorem h64_65 : Mixed 14549 14550 := r14549
private theorem h65_66 : Mixed 14550 14551 := g14549
private theorem h64_66 : Mixed 14549 14551 := mixed_join (b:=14550) h64_65 h65_66
private theorem h63_66 : Mixed 14544 14551 := mixed_join (b:=14549) h63_64 h64_66
private theorem h60_66 : Mixed 14537 14551 := mixed_join (b:=14544) h60_63 h63_66
private theorem h66_67 : Mixed 14551 14552 := r14551
private theorem h67_68 : Mixed 14552 14557 := g14551
private theorem h68_69 : Mixed 14557 14558 := r14557
private theorem h67_69 : Mixed 14552 14558 := mixed_join (b:=14557) h67_68 h68_69
private theorem h66_69 : Mixed 14551 14558 := mixed_join (b:=14552) h66_67 h67_69
private theorem h69_70 : Mixed 14558 14561 := g14557
private theorem h70_71 : Mixed 14561 14562 := r14561
private theorem h71_72 : Mixed 14562 14563 := g14561
private theorem h70_72 : Mixed 14561 14563 := mixed_join (b:=14562) h70_71 h71_72
private theorem h69_72 : Mixed 14558 14563 := mixed_join (b:=14561) h69_70 h70_72
private theorem h66_72 : Mixed 14551 14563 := mixed_join (b:=14558) h66_69 h69_72
private theorem h60_72 : Mixed 14537 14563 := mixed_join (b:=14551) h60_66 h66_72
private theorem h48_72 : Mixed 14461 14563 := mixed_join (b:=14537) h48_60 h60_72
private theorem h72_73 : Mixed 14563 14564 := r14563
private theorem h73_74 : Mixed 14564 14591 := g14563
private theorem h74_75 : Mixed 14591 14592 := r14591
private theorem h73_75 : Mixed 14564 14592 := mixed_join (b:=14591) h73_74 h74_75
private theorem h72_75 : Mixed 14563 14592 := mixed_join (b:=14564) h72_73 h73_75
private theorem h75_76 : Mixed 14592 14593 := g14591
private theorem h76_77 : Mixed 14593 14594 := r14593
private theorem h77_78 : Mixed 14594 14621 := g14593
private theorem h76_78 : Mixed 14593 14621 := mixed_join (b:=14594) h76_77 h77_78
private theorem h75_78 : Mixed 14592 14621 := mixed_join (b:=14593) h75_76 h76_78
private theorem h72_78 : Mixed 14563 14621 := mixed_join (b:=14592) h72_75 h75_78
private theorem h78_79 : Mixed 14621 14622 := r14621
private theorem h79_80 : Mixed 14622 14627 := g14621
private theorem h80_81 : Mixed 14627 14628 := r14627
private theorem h79_81 : Mixed 14622 14628 := mixed_join (b:=14627) h79_80 h80_81
private theorem h78_81 : Mixed 14621 14628 := mixed_join (b:=14622) h78_79 h79_81
private theorem h81_82 : Mixed 14628 14629 := g14627
private theorem h82_83 : Mixed 14629 14630 := r14629
private theorem h83_84 : Mixed 14630 14633 := g14629
private theorem h82_84 : Mixed 14629 14633 := mixed_join (b:=14630) h82_83 h83_84
private theorem h81_84 : Mixed 14628 14633 := mixed_join (b:=14629) h81_82 h82_84
private theorem h78_84 : Mixed 14621 14633 := mixed_join (b:=14628) h78_81 h81_84
private theorem h72_84 : Mixed 14563 14633 := mixed_join (b:=14621) h72_78 h78_84
private theorem h84_85 : Mixed 14633 14634 := r14633
private theorem h85_86 : Mixed 14634 14639 := g14633
private theorem h86_87 : Mixed 14639 14640 := r14639
private theorem h85_87 : Mixed 14634 14640 := mixed_join (b:=14639) h85_86 h86_87
private theorem h84_87 : Mixed 14633 14640 := mixed_join (b:=14634) h84_85 h85_87
private theorem h87_88 : Mixed 14640 14641 := g14639
private theorem h88_89 : Mixed 14641 14642 := r14641
private theorem h89_90 : Mixed 14642 14653 := g14641
private theorem h88_90 : Mixed 14641 14653 := mixed_join (b:=14642) h88_89 h89_90
private theorem h87_90 : Mixed 14640 14653 := mixed_join (b:=14641) h87_88 h88_90
private theorem h84_90 : Mixed 14633 14653 := mixed_join (b:=14640) h84_87 h87_90
private theorem h90_91 : Mixed 14653 14654 := r14653
private theorem h91_92 : Mixed 14654 14657 := g14653
private theorem h92_93 : Mixed 14657 14658 := r14657
private theorem h91_93 : Mixed 14654 14658 := mixed_join (b:=14657) h91_92 h92_93
private theorem h90_93 : Mixed 14653 14658 := mixed_join (b:=14654) h90_91 h91_93
private theorem h93_94 : Mixed 14658 14669 := g14657
private theorem h94_95 : Mixed 14669 14670 := r14669
private theorem h95_96 : Mixed 14670 14683 := g14669
private theorem h94_96 : Mixed 14669 14683 := mixed_join (b:=14670) h94_95 h95_96
private theorem h93_96 : Mixed 14658 14683 := mixed_join (b:=14669) h93_94 h94_96
private theorem h90_96 : Mixed 14653 14683 := mixed_join (b:=14658) h90_93 h93_96
private theorem h84_96 : Mixed 14633 14683 := mixed_join (b:=14653) h84_90 h90_96
private theorem h72_96 : Mixed 14563 14683 := mixed_join (b:=14633) h72_84 h84_96
private theorem h48_96 : Mixed 14461 14683 := mixed_join (b:=14563) h48_72 h72_96
private theorem h0_96 : Mixed 14221 14683 := mixed_join (b:=14461) h0_48 h48_96
public theorem rows : Mixed 14221 14683 := h0_96
end ButheNumeric.Rect.RectGroup036
