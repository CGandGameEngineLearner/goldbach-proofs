module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup122
private theorem s56897x0_1 : Sum (candidate 56897) 1 173 179 := checked (by decide +kernel)
private theorem p56897x0_1 : Sum (page 56897) 0 32 16140 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56897x1_2 : Sum (page 56897) 32 32 (-12975) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56897x0_2 : Sum (page 56897) 0 64 3165 := join (a:=0) (n:=32) (m:=32) (z:=16140) (w:=(-12975)) p56897x0_1 p56897x1_2
private theorem p56897x2_3 : Sum (page 56897) 64 32 (-16635) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56897x3_4 : Sum (page 56897) 96 3 11043 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56897x2_4 : Sum (page 56897) 64 35 (-5592) := join (a:=64) (n:=32) (m:=3) (z:=(-16635)) (w:=11043) p56897x2_3 p56897x3_4
private theorem p56897x0_4 : Sum (page 56897) 0 99 (-2427) := join (a:=0) (n:=64) (m:=35) (z:=3165) (w:=(-5592)) p56897x0_2 p56897x2_4
private theorem r56897 : Mixed 56897 56898 := rect_one (certify (K:=173) (blocks:=99) (s:=179) (t:=(-2427)) (by decide +kernel) s56897x0_1 p56897x0_4 (by decide +kernel))
private theorem g56897 : Mixed 56898 56909 := from_sparse (skip_interval (n:=11) (w:=0x101202028200e02018102202) (by decide +kernel))
private theorem s56909x0_1 : Sum (candidate 56909) 1 173 249 := checked (by decide +kernel)
private theorem p56909x0_1 : Sum (page 56909) 0 32 16171 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56909x1_2 : Sum (page 56909) 32 32 (-13032) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56909x0_2 : Sum (page 56909) 0 64 3139 := join (a:=0) (n:=32) (m:=32) (z:=16171) (w:=(-13032)) p56909x0_1 p56909x1_2
private theorem p56909x2_3 : Sum (page 56909) 64 32 (-16681) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56909x3_4 : Sum (page 56909) 96 3 11045 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56909x2_4 : Sum (page 56909) 64 35 (-5636) := join (a:=64) (n:=32) (m:=3) (z:=(-16681)) (w:=11045) p56909x2_3 p56909x3_4
private theorem p56909x0_4 : Sum (page 56909) 0 99 (-2497) := join (a:=0) (n:=64) (m:=35) (z:=3139) (w:=(-5636)) p56909x0_2 p56909x2_4
private theorem r56909 : Mixed 56909 56910 := rect_one (certify (K:=173) (blocks:=99) (s:=249) (t:=(-2497)) (by decide +kernel) s56909x0_1 p56909x0_4 (by decide +kernel))
private theorem g56909 : Mixed 56910 56911 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s56911x0_1 : Sum (candidate 56911) 1 173 247 := checked (by decide +kernel)
private theorem p56911x0_1 : Sum (page 56911) 0 32 16195 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56911x1_2 : Sum (page 56911) 32 32 (-13049) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56911x0_2 : Sum (page 56911) 0 64 3146 := join (a:=0) (n:=32) (m:=32) (z:=16195) (w:=(-13049)) p56911x0_1 p56911x1_2
private theorem p56911x2_3 : Sum (page 56911) 64 32 (-16690) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56911x3_4 : Sum (page 56911) 96 3 11049 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56911x2_4 : Sum (page 56911) 64 35 (-5641) := join (a:=64) (n:=32) (m:=3) (z:=(-16690)) (w:=11049) p56911x2_3 p56911x3_4
private theorem p56911x0_4 : Sum (page 56911) 0 99 (-2495) := join (a:=0) (n:=64) (m:=35) (z:=3146) (w:=(-5641)) p56911x0_2 p56911x2_4
private theorem r56911 : Mixed 56911 56912 := rect_one (certify (K:=173) (blocks:=99) (s:=247) (t:=(-2495)) (by decide +kernel) s56911x0_1 p56911x0_4 (by decide +kernel))
private theorem g56911 : Mixed 56912 56921 := from_sparse (skip_interval (n:=9) (w:=0x8018080e04028080610) (by decide +kernel))
private theorem s56921x0_1 : Sum (candidate 56921) 1 173 259 := checked (by decide +kernel)
private theorem p56921x0_1 : Sum (page 56921) 0 32 16241 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56921x1_2 : Sum (page 56921) 32 32 (-13131) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56921x0_2 : Sum (page 56921) 0 64 3110 := join (a:=0) (n:=32) (m:=32) (z:=16241) (w:=(-13131)) p56921x0_1 p56921x1_2
private theorem p56921x2_3 : Sum (page 56921) 64 32 (-16675) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56921x3_4 : Sum (page 56921) 96 3 11058 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56921x2_4 : Sum (page 56921) 64 35 (-5617) := join (a:=64) (n:=32) (m:=3) (z:=(-16675)) (w:=11058) p56921x2_3 p56921x3_4
private theorem p56921x0_4 : Sum (page 56921) 0 99 (-2507) := join (a:=0) (n:=64) (m:=35) (z:=3110) (w:=(-5617)) p56921x0_2 p56921x2_4
private theorem r56921 : Mixed 56921 56922 := rect_one (certify (K:=173) (blocks:=99) (s:=259) (t:=(-2507)) (by decide +kernel) s56921x0_1 p56921x0_4 (by decide +kernel))
private theorem g56921 : Mixed 56922 56923 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s56923x0_1 : Sum (candidate 56923) 1 173 239 := checked (by decide +kernel)
private theorem p56923x0_1 : Sum (page 56923) 0 32 16245 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56923x1_2 : Sum (page 56923) 32 32 (-13118) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56923x0_2 : Sum (page 56923) 0 64 3127 := join (a:=0) (n:=32) (m:=32) (z:=16245) (w:=(-13118)) p56923x0_1 p56923x1_2
private theorem p56923x2_3 : Sum (page 56923) 64 32 (-16673) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56923x3_4 : Sum (page 56923) 96 3 11059 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56923x2_4 : Sum (page 56923) 64 35 (-5614) := join (a:=64) (n:=32) (m:=3) (z:=(-16673)) (w:=11059) p56923x2_3 p56923x3_4
private theorem p56923x0_4 : Sum (page 56923) 0 99 (-2487) := join (a:=0) (n:=64) (m:=35) (z:=3127) (w:=(-5614)) p56923x0_2 p56923x2_4
private theorem r56923 : Mixed 56923 56924 := rect_one (certify (K:=173) (blocks:=99) (s:=239) (t:=(-2487)) (by decide +kernel) s56923x0_1 p56923x0_4 (by decide +kernel))
private theorem g56923 : Mixed 56924 56929 := from_sparse (skip_interval (n:=5) (w:=0x20068081204) (by decide +kernel))
private theorem s56929x0_1 : Sum (candidate 56929) 1 173 239 := checked (by decide +kernel)
private theorem p56929x0_1 : Sum (page 56929) 0 32 16224 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56929x1_2 : Sum (page 56929) 32 32 (-13088) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56929x0_2 : Sum (page 56929) 0 64 3136 := join (a:=0) (n:=32) (m:=32) (z:=16224) (w:=(-13088)) p56929x0_1 p56929x1_2
private theorem p56929x2_3 : Sum (page 56929) 64 32 (-16686) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56929x3_4 : Sum (page 56929) 96 3 11063 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56929x2_4 : Sum (page 56929) 64 35 (-5623) := join (a:=64) (n:=32) (m:=3) (z:=(-16686)) (w:=11063) p56929x2_3 p56929x3_4
private theorem p56929x0_4 : Sum (page 56929) 0 99 (-2487) := join (a:=0) (n:=64) (m:=35) (z:=3136) (w:=(-5623)) p56929x0_2 p56929x2_4
private theorem r56929 : Mixed 56929 56930 := rect_one (certify (K:=173) (blocks:=99) (s:=239) (t:=(-2487)) (by decide +kernel) s56929x0_1 p56929x0_4 (by decide +kernel))
private theorem g56929 : Mixed 56930 56941 := from_sparse (skip_interval (n:=11) (w:=0x10c202018200a02628100602) (by decide +kernel))
private theorem s56941x0_1 : Sum (candidate 56941) 1 173 256 := checked (by decide +kernel)
private theorem p56941x0_1 : Sum (page 56941) 0 32 16183 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56941x1_2 : Sum (page 56941) 32 32 (-13075) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56941x0_2 : Sum (page 56941) 0 64 3108 := join (a:=0) (n:=32) (m:=32) (z:=16183) (w:=(-13075)) p56941x0_1 p56941x1_2
private theorem p56941x2_3 : Sum (page 56941) 64 32 (-16683) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56941x3_4 : Sum (page 56941) 96 3 11071 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56941x2_4 : Sum (page 56941) 64 35 (-5612) := join (a:=64) (n:=32) (m:=3) (z:=(-16683)) (w:=11071) p56941x2_3 p56941x3_4
private theorem p56941x0_4 : Sum (page 56941) 0 99 (-2504) := join (a:=0) (n:=64) (m:=35) (z:=3108) (w:=(-5612)) p56941x0_2 p56941x2_4
private theorem r56941 : Mixed 56941 56942 := rect_one (certify (K:=173) (blocks:=99) (s:=256) (t:=(-2504)) (by decide +kernel) s56941x0_1 p56941x0_4 (by decide +kernel))
private theorem g56941 : Mixed 56942 56951 := from_sparse (skip_interval (n:=9) (w:=0x201810160202840a202) (by decide +kernel))
private theorem s56951x0_1 : Sum (candidate 56951) 1 173 243 := checked (by decide +kernel)
private theorem p56951x0_1 : Sum (page 56951) 0 32 16133 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56951x1_2 : Sum (page 56951) 32 32 (-13055) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56951x0_2 : Sum (page 56951) 0 64 3078 := join (a:=0) (n:=32) (m:=32) (z:=16133) (w:=(-13055)) p56951x0_1 p56951x1_2
private theorem p56951x2_3 : Sum (page 56951) 64 32 (-16628) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56951x3_4 : Sum (page 56951) 96 3 11059 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56951x2_4 : Sum (page 56951) 64 35 (-5569) := join (a:=64) (n:=32) (m:=3) (z:=(-16628)) (w:=11059) p56951x2_3 p56951x3_4
private theorem p56951x0_4 : Sum (page 56951) 0 99 (-2491) := join (a:=0) (n:=64) (m:=35) (z:=3078) (w:=(-5569)) p56951x0_2 p56951x2_4
private theorem r56951 : Mixed 56951 56952 := rect_one (certify (K:=173) (blocks:=99) (s:=243) (t:=(-2491)) (by decide +kernel) s56951x0_1 p56951x0_4 (by decide +kernel))
private theorem g56951 : Mixed 56952 56957 := from_sparse (skip_interval (n:=5) (w:=0x4018095208) (by decide +kernel))
private theorem s56957x0_1 : Sum (candidate 56957) 1 173 228 := checked (by decide +kernel)
private theorem p56957x0_1 : Sum (page 56957) 0 32 16098 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56957x1_2 : Sum (page 56957) 32 32 (-13017) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56957x0_2 : Sum (page 56957) 0 64 3081 := join (a:=0) (n:=32) (m:=32) (z:=16098) (w:=(-13017)) p56957x0_1 p56957x1_2
private theorem p56957x2_3 : Sum (page 56957) 64 32 (-16626) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56957x3_4 : Sum (page 56957) 96 3 11069 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56957x2_4 : Sum (page 56957) 64 35 (-5557) := join (a:=64) (n:=32) (m:=3) (z:=(-16626)) (w:=11069) p56957x2_3 p56957x3_4
private theorem p56957x0_4 : Sum (page 56957) 0 99 (-2476) := join (a:=0) (n:=64) (m:=35) (z:=3081) (w:=(-5557)) p56957x0_2 p56957x2_4
private theorem r56957 : Mixed 56957 56958 := rect_one (certify (K:=173) (blocks:=99) (s:=228) (t:=(-2476)) (by decide +kernel) s56957x0_1 p56957x0_4 (by decide +kernel))
private theorem g56957 : Mixed 56958 56963 := from_sparse (skip_interval (n:=5) (w:=0x204a000e02) (by decide +kernel))
private theorem s56963x0_1 : Sum (candidate 56963) 1 173 211 := checked (by decide +kernel)
private theorem p56963x0_1 : Sum (page 56963) 0 32 16107 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56963x1_2 : Sum (page 56963) 32 32 (-13026) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56963x0_2 : Sum (page 56963) 0 64 3081 := join (a:=0) (n:=32) (m:=32) (z:=16107) (w:=(-13026)) p56963x0_1 p56963x1_2
private theorem p56963x2_3 : Sum (page 56963) 64 32 (-16610) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56963x3_4 : Sum (page 56963) 96 3 11070 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56963x2_4 : Sum (page 56963) 64 35 (-5540) := join (a:=64) (n:=32) (m:=3) (z:=(-16610)) (w:=11070) p56963x2_3 p56963x3_4
private theorem p56963x0_4 : Sum (page 56963) 0 99 (-2459) := join (a:=0) (n:=64) (m:=35) (z:=3081) (w:=(-5540)) p56963x0_2 p56963x2_4
private theorem r56963 : Mixed 56963 56964 := rect_one (certify (K:=173) (blocks:=99) (s:=211) (t:=(-2459)) (by decide +kernel) s56963x0_1 p56963x0_4 (by decide +kernel))
private theorem g56963 : Mixed 56964 56983 := from_sparse (skip_interval (n:=19) (w:=0x8260404809c6100c80806040b8081608018080a04) (by decide +kernel))
private theorem s56983x0_1 : Sum (candidate 56983) 1 173 174 := checked (by decide +kernel)
private theorem p56983x0_1 : Sum (page 56983) 0 32 16180 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56983x1_2 : Sum (page 56983) 32 32 (-13031) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56983x0_2 : Sum (page 56983) 0 64 3149 := join (a:=0) (n:=32) (m:=32) (z:=16180) (w:=(-13031)) p56983x0_1 p56983x1_2
private theorem p56983x2_3 : Sum (page 56983) 64 32 (-16641) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56983x3_4 : Sum (page 56983) 96 3 11070 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56983x2_4 : Sum (page 56983) 64 35 (-5571) := join (a:=64) (n:=32) (m:=3) (z:=(-16641)) (w:=11070) p56983x2_3 p56983x3_4
private theorem p56983x0_4 : Sum (page 56983) 0 99 (-2422) := join (a:=0) (n:=64) (m:=35) (z:=3149) (w:=(-5571)) p56983x0_2 p56983x2_4
private theorem r56983 : Mixed 56983 56984 := rect_one (certify (K:=173) (blocks:=99) (s:=174) (t:=(-2422)) (by decide +kernel) s56983x0_1 p56983x0_4 (by decide +kernel))
private theorem g56983 : Mixed 56984 56989 := from_sparse (skip_interval (n:=5) (w:=0x4188080608) (by decide +kernel))
private theorem s56989x0_1 : Sum (candidate 56989) 1 173 182 := checked (by decide +kernel)
private theorem p56989x0_1 : Sum (page 56989) 0 32 16131 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56989x1_2 : Sum (page 56989) 32 32 (-13012) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56989x0_2 : Sum (page 56989) 0 64 3119 := join (a:=0) (n:=32) (m:=32) (z:=16131) (w:=(-13012)) p56989x0_1 p56989x1_2
private theorem p56989x2_3 : Sum (page 56989) 64 32 (-16625) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56989x3_4 : Sum (page 56989) 96 3 11076 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56989x2_4 : Sum (page 56989) 64 35 (-5549) := join (a:=64) (n:=32) (m:=3) (z:=(-16625)) (w:=11076) p56989x2_3 p56989x3_4
private theorem p56989x0_4 : Sum (page 56989) 0 99 (-2430) := join (a:=0) (n:=64) (m:=35) (z:=3119) (w:=(-5549)) p56989x0_2 p56989x2_4
private theorem r56989 : Mixed 56989 56990 := rect_one (certify (K:=173) (blocks:=99) (s:=182) (t:=(-2430)) (by decide +kernel) s56989x0_1 p56989x0_4 (by decide +kernel))
private theorem g56989 : Mixed 56990 56993 := from_sparse (skip_interval (n:=3) (w:=0x800602) (by decide +kernel))
private theorem s56993x0_1 : Sum (candidate 56993) 1 173 153 := checked (by decide +kernel)
private theorem p56993x0_1 : Sum (page 56993) 0 32 16162 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56993x1_2 : Sum (page 56993) 32 32 (-13010) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56993x0_2 : Sum (page 56993) 0 64 3152 := join (a:=0) (n:=32) (m:=32) (z:=16162) (w:=(-13010)) p56993x0_1 p56993x1_2
private theorem p56993x2_3 : Sum (page 56993) 64 32 (-16631) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56993x3_4 : Sum (page 56993) 96 3 11078 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56993x2_4 : Sum (page 56993) 64 35 (-5553) := join (a:=64) (n:=32) (m:=3) (z:=(-16631)) (w:=11078) p56993x2_3 p56993x3_4
private theorem p56993x0_4 : Sum (page 56993) 0 99 (-2401) := join (a:=0) (n:=64) (m:=35) (z:=3152) (w:=(-5553)) p56993x0_2 p56993x2_4
private theorem r56993 : Mixed 56993 56994 := rect_one (certify (K:=173) (blocks:=99) (s:=153) (t:=(-2401)) (by decide +kernel) s56993x0_1 p56993x0_4 (by decide +kernel))
private theorem g56993 : Mixed 56994 56999 := from_sparse (skip_interval (n:=5) (w:=0x20d8100a02) (by decide +kernel))
private theorem s56999x0_1 : Sum (candidate 56999) 1 173 163 := checked (by decide +kernel)
private theorem p56999x0_1 : Sum (page 56999) 0 32 16148 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56999x1_2 : Sum (page 56999) 32 32 (-12989) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56999x0_2 : Sum (page 56999) 0 64 3159 := join (a:=0) (n:=32) (m:=32) (z:=16148) (w:=(-12989)) p56999x0_1 p56999x1_2
private theorem p56999x2_3 : Sum (page 56999) 64 32 (-16634) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56999x3_4 : Sum (page 56999) 96 3 11064 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56999x2_4 : Sum (page 56999) 64 35 (-5570) := join (a:=64) (n:=32) (m:=3) (z:=(-16634)) (w:=11064) p56999x2_3 p56999x3_4
private theorem p56999x0_4 : Sum (page 56999) 0 99 (-2411) := join (a:=0) (n:=64) (m:=35) (z:=3159) (w:=(-5570)) p56999x0_2 p56999x2_4
private theorem r56999 : Mixed 56999 57000 := rect_one (certify (K:=173) (blocks:=99) (s:=163) (t:=(-2411)) (by decide +kernel) s56999x0_1 p56999x0_4 (by decide +kernel))
private theorem g56999 : Mixed 57000 57037 := from_sparse (skip_interval (n:=37) (w:=0x4028081208068080e040180832403f8080604098082e08048081604178080610368080a04018080e08) (by decide +kernel))
private theorem s57037x0_1 : Sum (candidate 57037) 1 172 156 := checked (by decide +kernel)
private theorem p57037x0_1 : Sum (page 57037) 0 32 16172 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57037x1_2 : Sum (page 57037) 32 32 (-12989) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57037x0_2 : Sum (page 57037) 0 64 3183 := join (a:=0) (n:=32) (m:=32) (z:=16172) (w:=(-12989)) p57037x0_1 p57037x1_2
private theorem p57037x2_3 : Sum (page 57037) 64 32 (-16617) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57037x3_4 : Sum (page 57037) 96 3 11043 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57037x2_4 : Sum (page 57037) 64 35 (-5574) := join (a:=64) (n:=32) (m:=3) (z:=(-16617)) (w:=11043) p57037x2_3 p57037x3_4
private theorem p57037x0_4 : Sum (page 57037) 0 99 (-2391) := join (a:=0) (n:=64) (m:=35) (z:=3183) (w:=(-5574)) p57037x0_2 p57037x2_4
private theorem r57037 : Mixed 57037 57038 := rect_one (certify (K:=172) (blocks:=99) (s:=156) (t:=(-2391)) (by decide +kernel) s57037x0_1 p57037x0_4 (by decide +kernel))
private theorem g57037 : Mixed 57038 57041 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s57041x0_1 : Sum (candidate 57041) 1 172 163 := checked (by decide +kernel)
private theorem p57041x0_1 : Sum (page 57041) 0 32 16164 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57041x1_2 : Sum (page 57041) 32 32 (-12995) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57041x0_2 : Sum (page 57041) 0 64 3169 := join (a:=0) (n:=32) (m:=32) (z:=16164) (w:=(-12995)) p57041x0_1 p57041x1_2
private theorem p57041x2_3 : Sum (page 57041) 64 32 (-16609) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57041x3_4 : Sum (page 57041) 96 3 11042 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57041x2_4 : Sum (page 57041) 64 35 (-5567) := join (a:=64) (n:=32) (m:=3) (z:=(-16609)) (w:=11042) p57041x2_3 p57041x3_4
private theorem p57041x0_4 : Sum (page 57041) 0 99 (-2398) := join (a:=0) (n:=64) (m:=35) (z:=3169) (w:=(-5567)) p57041x0_2 p57041x2_4
private theorem r57041 : Mixed 57041 57042 := rect_one (certify (K:=172) (blocks:=99) (s:=163) (t:=(-2398)) (by decide +kernel) s57041x0_1 p57041x0_4 (by decide +kernel))
private theorem g57041 : Mixed 57042 57047 := from_sparse (skip_interval (n:=5) (w:=0x2018100e02) (by decide +kernel))
private theorem s57047x0_1 : Sum (candidate 57047) 1 172 167 := checked (by decide +kernel)
private theorem p57047x0_1 : Sum (page 57047) 0 32 16139 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57047x1_2 : Sum (page 57047) 32 32 (-12986) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57047x0_2 : Sum (page 57047) 0 64 3153 := join (a:=0) (n:=32) (m:=32) (z:=16139) (w:=(-12986)) p57047x0_1 p57047x1_2
private theorem p57047x2_3 : Sum (page 57047) 64 32 (-16593) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57047x3_4 : Sum (page 57047) 96 3 11038 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57047x2_4 : Sum (page 57047) 64 35 (-5555) := join (a:=64) (n:=32) (m:=3) (z:=(-16593)) (w:=11038) p57047x2_3 p57047x3_4
private theorem p57047x0_4 : Sum (page 57047) 0 99 (-2402) := join (a:=0) (n:=64) (m:=35) (z:=3153) (w:=(-5555)) p57047x0_2 p57047x2_4
private theorem r57047 : Mixed 57047 57048 := rect_one (certify (K:=172) (blocks:=99) (s:=167) (t:=(-2402)) (by decide +kernel) s57047x0_1 p57047x0_4 (by decide +kernel))
private theorem g57047 : Mixed 57048 57059 := from_sparse (skip_interval (n:=11) (w:=0x806200280876040d808b208) (by decide +kernel))
private theorem s57059x0_1 : Sum (candidate 57059) 1 172 146 := checked (by decide +kernel)
private theorem p57059x0_1 : Sum (page 57059) 0 32 16123 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57059x1_2 : Sum (page 57059) 32 32 (-13034) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57059x0_2 : Sum (page 57059) 0 64 3089 := join (a:=0) (n:=32) (m:=32) (z:=16123) (w:=(-13034)) p57059x0_1 p57059x1_2
private theorem p57059x2_3 : Sum (page 57059) 64 32 (-16508) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57059x3_4 : Sum (page 57059) 96 3 11038 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57059x2_4 : Sum (page 57059) 64 35 (-5470) := join (a:=64) (n:=32) (m:=3) (z:=(-16508)) (w:=11038) p57059x2_3 p57059x3_4
private theorem p57059x0_4 : Sum (page 57059) 0 99 (-2381) := join (a:=0) (n:=64) (m:=35) (z:=3089) (w:=(-5470)) p57059x0_2 p57059x2_4
private theorem r57059 : Mixed 57059 57060 := rect_one (certify (K:=172) (blocks:=99) (s:=146) (t:=(-2381)) (by decide +kernel) s57059x0_1 p57059x0_4 (by decide +kernel))
private theorem g57059 : Mixed 57060 57073 := from_sparse (skip_interval (n:=13) (w:=0x100380812044a8080a08018085604) (by decide +kernel))
private theorem s57073x0_1 : Sum (candidate 57073) 1 172 167 := checked (by decide +kernel)
private theorem p57073x0_1 : Sum (page 57073) 0 32 16104 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57073x1_2 : Sum (page 57073) 32 32 (-13051) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57073x0_2 : Sum (page 57073) 0 64 3053 := join (a:=0) (n:=32) (m:=32) (z:=16104) (w:=(-13051)) p57073x0_1 p57073x1_2
private theorem p57073x2_3 : Sum (page 57073) 64 32 (-16494) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57073x3_4 : Sum (page 57073) 96 3 11039 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57073x2_4 : Sum (page 57073) 64 35 (-5455) := join (a:=64) (n:=32) (m:=3) (z:=(-16494)) (w:=11039) p57073x2_3 p57073x3_4
private theorem p57073x0_4 : Sum (page 57073) 0 99 (-2402) := join (a:=0) (n:=64) (m:=35) (z:=3053) (w:=(-5455)) p57073x0_2 p57073x2_4
private theorem r57073 : Mixed 57073 57074 := rect_one (certify (K:=172) (blocks:=99) (s:=167) (t:=(-2402)) (by decide +kernel) s57073x0_1 p57073x0_4 (by decide +kernel))
private theorem g57073 : Mixed 57074 57077 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s57077x0_1 : Sum (candidate 57077) 1 172 167 := checked (by decide +kernel)
private theorem p57077x0_1 : Sum (page 57077) 0 32 16089 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57077x1_2 : Sum (page 57077) 32 32 (-13043) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57077x0_2 : Sum (page 57077) 0 64 3046 := join (a:=0) (n:=32) (m:=32) (z:=16089) (w:=(-13043)) p57077x0_1 p57077x1_2
private theorem p57077x2_3 : Sum (page 57077) 64 32 (-16490) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57077x3_4 : Sum (page 57077) 96 3 11042 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57077x2_4 : Sum (page 57077) 64 35 (-5448) := join (a:=64) (n:=32) (m:=3) (z:=(-16490)) (w:=11042) p57077x2_3 p57077x3_4
private theorem p57077x0_4 : Sum (page 57077) 0 99 (-2402) := join (a:=0) (n:=64) (m:=35) (z:=3046) (w:=(-5448)) p57077x0_2 p57077x2_4
private theorem r57077 : Mixed 57077 57078 := rect_one (certify (K:=172) (blocks:=99) (s:=167) (t:=(-2402)) (by decide +kernel) s57077x0_1 p57077x0_4 (by decide +kernel))
private theorem g57077 : Mixed 57078 57089 := from_sparse (skip_interval (n:=11) (w:=0x37c1202028101a02018201602) (by decide +kernel))
private theorem s57089x0_1 : Sum (candidate 57089) 1 172 114 := checked (by decide +kernel)
private theorem p57089x0_1 : Sum (page 57089) 0 32 16128 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57089x1_2 : Sum (page 57089) 32 32 (-13014) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57089x0_2 : Sum (page 57089) 0 64 3114 := join (a:=0) (n:=32) (m:=32) (z:=16128) (w:=(-13014)) p57089x0_1 p57089x1_2
private theorem p57089x2_3 : Sum (page 57089) 64 32 (-16503) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57089x3_4 : Sum (page 57089) 96 3 11040 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57089x2_4 : Sum (page 57089) 64 35 (-5463) := join (a:=64) (n:=32) (m:=3) (z:=(-16503)) (w:=11040) p57089x2_3 p57089x3_4
private theorem p57089x0_4 : Sum (page 57089) 0 99 (-2349) := join (a:=0) (n:=64) (m:=35) (z:=3114) (w:=(-5463)) p57089x0_2 p57089x2_4
private theorem r57089 : Mixed 57089 57090 := rect_one (certify (K:=172) (blocks:=99) (s:=114) (t:=(-2349)) (by decide +kernel) s57089x0_1 p57089x0_4 (by decide +kernel))
private theorem g57089 : Mixed 57090 57097 := from_sparse (skip_interval (n:=7) (w:=0x200a02018104a02) (by decide +kernel))
private theorem s57097x0_1 : Sum (candidate 57097) 1 172 133 := checked (by decide +kernel)
private theorem p57097x0_1 : Sum (page 57097) 0 32 16134 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57097x1_2 : Sum (page 57097) 32 32 (-13030) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57097x0_2 : Sum (page 57097) 0 64 3104 := join (a:=0) (n:=32) (m:=32) (z:=16134) (w:=(-13030)) p57097x0_1 p57097x1_2
private theorem p57097x2_3 : Sum (page 57097) 64 32 (-16500) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57097x3_4 : Sum (page 57097) 96 3 11028 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57097x2_4 : Sum (page 57097) 64 35 (-5472) := join (a:=64) (n:=32) (m:=3) (z:=(-16500)) (w:=11028) p57097x2_3 p57097x3_4
private theorem p57097x0_4 : Sum (page 57097) 0 99 (-2368) := join (a:=0) (n:=64) (m:=35) (z:=3104) (w:=(-5472)) p57097x0_2 p57097x2_4
private theorem r57097 : Mixed 57097 57098 := rect_one (certify (K:=172) (blocks:=99) (s:=133) (t:=(-2368)) (by decide +kernel) s57097x0_1 p57097x0_4 (by decide +kernel))
private theorem g57097 : Mixed 57098 57107 := from_sparse (skip_interval (n:=9) (w:=0x2758402202058100602) (by decide +kernel))
private theorem s57107x0_1 : Sum (candidate 57107) 1 172 156 := checked (by decide +kernel)
private theorem p57107x0_1 : Sum (page 57107) 0 32 16136 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57107x1_2 : Sum (page 57107) 32 32 (-13029) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57107x0_2 : Sum (page 57107) 0 64 3107 := join (a:=0) (n:=32) (m:=32) (z:=16136) (w:=(-13029)) p57107x0_1 p57107x1_2
private theorem p57107x2_3 : Sum (page 57107) 64 32 (-16523) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57107x3_4 : Sum (page 57107) 96 3 11025 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57107x2_4 : Sum (page 57107) 64 35 (-5498) := join (a:=64) (n:=32) (m:=3) (z:=(-16523)) (w:=11025) p57107x2_3 p57107x3_4
private theorem p57107x0_4 : Sum (page 57107) 0 99 (-2391) := join (a:=0) (n:=64) (m:=35) (z:=3107) (w:=(-5498)) p57107x0_2 p57107x2_4
private theorem r57107 : Mixed 57107 57108 := rect_one (certify (K:=172) (blocks:=99) (s:=156) (t:=(-2391)) (by decide +kernel) s57107x0_1 p57107x0_4 (by decide +kernel))
private theorem g57107 : Mixed 57108 57119 := from_sparse (skip_interval (n:=11) (w:=0x80604028080e08018081a04) (by decide +kernel))
private theorem s57119x0_1 : Sum (candidate 57119) 1 172 74 := checked (by decide +kernel)
private theorem p57119x0_1 : Sum (page 57119) 0 32 16139 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57119x1_2 : Sum (page 57119) 32 32 (-12958) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57119x0_2 : Sum (page 57119) 0 64 3181 := join (a:=0) (n:=32) (m:=32) (z:=16139) (w:=(-12958)) p57119x0_1 p57119x1_2
private theorem p57119x2_3 : Sum (page 57119) 64 32 (-16508) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57119x3_4 : Sum (page 57119) 96 3 11018 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57119x2_4 : Sum (page 57119) 64 35 (-5490) := join (a:=64) (n:=32) (m:=3) (z:=(-16508)) (w:=11018) p57119x2_3 p57119x3_4
private theorem p57119x0_4 : Sum (page 57119) 0 99 (-2309) := join (a:=0) (n:=64) (m:=35) (z:=3181) (w:=(-5490)) p57119x0_2 p57119x2_4
private theorem r57119 : Mixed 57119 57120 := rect_one (certify (K:=172) (blocks:=99) (s:=74) (t:=(-2309)) (by decide +kernel) s57119x0_1 p57119x0_4 (by decide +kernel))
private theorem g57119 : Mixed 57120 57121 := from_sparse (skip_interval (n:=1) (w:=0x20) (by decide +kernel))
private theorem s57121x0_1 : Sum (candidate 57121) 1 172 65 := checked (by decide +kernel)
private theorem p57121x0_1 : Sum (page 57121) 0 32 16156 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57121x1_2 : Sum (page 57121) 32 32 (-12949) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57121x0_2 : Sum (page 57121) 0 64 3207 := join (a:=0) (n:=32) (m:=32) (z:=16156) (w:=(-12949)) p57121x0_1 p57121x1_2
private theorem p57121x2_3 : Sum (page 57121) 64 32 (-16521) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57121x3_4 : Sum (page 57121) 96 3 11014 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57121x2_4 : Sum (page 57121) 64 35 (-5507) := join (a:=64) (n:=32) (m:=3) (z:=(-16521)) (w:=11014) p57121x2_3 p57121x3_4
private theorem p57121x0_4 : Sum (page 57121) 0 99 (-2300) := join (a:=0) (n:=64) (m:=35) (z:=3207) (w:=(-5507)) p57121x0_2 p57121x2_4
private theorem r57121 : Mixed 57121 57122 := rect_one (certify (K:=172) (blocks:=99) (s:=65) (t:=(-2300)) (by decide +kernel) s57121x0_1 p57121x0_4 (by decide +kernel))
private theorem g57121 : Mixed 57122 57131 := from_sparse (skip_interval (n:=9) (w:=0x2018200e023e8101202) (by decide +kernel))
private theorem s57131x0_1 : Sum (candidate 57131) 1 172 109 := checked (by decide +kernel)
private theorem p57131x0_1 : Sum (page 57131) 0 32 16121 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57131x1_2 : Sum (page 57131) 32 32 (-12938) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57131x0_2 : Sum (page 57131) 0 64 3183 := join (a:=0) (n:=32) (m:=32) (z:=16121) (w:=(-12938)) p57131x0_1 p57131x1_2
private theorem p57131x2_3 : Sum (page 57131) 64 32 (-16528) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57131x3_4 : Sum (page 57131) 96 3 11001 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57131x2_4 : Sum (page 57131) 64 35 (-5527) := join (a:=64) (n:=32) (m:=3) (z:=(-16528)) (w:=11001) p57131x2_3 p57131x3_4
private theorem p57131x0_4 : Sum (page 57131) 0 99 (-2344) := join (a:=0) (n:=64) (m:=35) (z:=3183) (w:=(-5527)) p57131x0_2 p57131x2_4
private theorem r57131 : Mixed 57131 57132 := rect_one (certify (K:=172) (blocks:=99) (s:=109) (t:=(-2344)) (by decide +kernel) s57131x0_1 p57131x0_4 (by decide +kernel))
private theorem g57131 : Mixed 57132 57139 := from_sparse (skip_interval (n:=7) (w:=0x82210018082604) (by decide +kernel))
private theorem s57139x0_1 : Sum (candidate 57139) 1 172 174 := checked (by decide +kernel)
private theorem p57139x0_1 : Sum (page 57139) 0 32 16074 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57139x1_2 : Sum (page 57139) 32 32 (-12965) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57139x0_2 : Sum (page 57139) 0 64 3109 := join (a:=0) (n:=32) (m:=32) (z:=16074) (w:=(-12965)) p57139x0_1 p57139x1_2
private theorem p57139x2_3 : Sum (page 57139) 64 32 (-16520) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57139x3_4 : Sum (page 57139) 96 3 11002 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57139x2_4 : Sum (page 57139) 64 35 (-5518) := join (a:=64) (n:=32) (m:=3) (z:=(-16520)) (w:=11002) p57139x2_3 p57139x3_4
private theorem p57139x0_4 : Sum (page 57139) 0 99 (-2409) := join (a:=0) (n:=64) (m:=35) (z:=3109) (w:=(-5518)) p57139x0_2 p57139x2_4
private theorem r57139 : Mixed 57139 57140 := rect_one (certify (K:=172) (blocks:=99) (s:=174) (t:=(-2409)) (by decide +kernel) s57139x0_1 p57139x0_4 (by decide +kernel))
private theorem g57139 : Mixed 57140 57143 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s57143x0_1 : Sum (candidate 57143) 1 172 173 := checked (by decide +kernel)
private theorem p57143x0_1 : Sum (page 57143) 0 32 16102 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57143x1_2 : Sum (page 57143) 32 32 (-12997) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57143x0_2 : Sum (page 57143) 0 64 3105 := join (a:=0) (n:=32) (m:=32) (z:=16102) (w:=(-12997)) p57143x0_1 p57143x1_2
private theorem p57143x2_3 : Sum (page 57143) 64 32 (-16519) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57143x3_4 : Sum (page 57143) 96 3 11006 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57143x2_4 : Sum (page 57143) 64 35 (-5513) := join (a:=64) (n:=32) (m:=3) (z:=(-16519)) (w:=11006) p57143x2_3 p57143x3_4
private theorem p57143x0_4 : Sum (page 57143) 0 99 (-2408) := join (a:=0) (n:=64) (m:=35) (z:=3105) (w:=(-5513)) p57143x0_2 p57143x2_4
private theorem r57143 : Mixed 57143 57144 := rect_one (certify (K:=172) (blocks:=99) (s:=173) (t:=(-2408)) (by decide +kernel) s57143x0_1 p57143x0_4 (by decide +kernel))
private theorem g57143 : Mixed 57144 57149 := from_sparse (skip_interval (n:=5) (w:=0x4018080a08) (by decide +kernel))
private theorem s57149x0_1 : Sum (candidate 57149) 1 172 162 := checked (by decide +kernel)
private theorem p57149x0_1 : Sum (page 57149) 0 32 16139 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57149x1_2 : Sum (page 57149) 32 32 (-13006) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57149x0_2 : Sum (page 57149) 0 64 3133 := join (a:=0) (n:=32) (m:=32) (z:=16139) (w:=(-13006)) p57149x0_1 p57149x1_2
private theorem p57149x2_3 : Sum (page 57149) 64 32 (-16528) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57149x3_4 : Sum (page 57149) 96 3 10998 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57149x2_4 : Sum (page 57149) 64 35 (-5530) := join (a:=64) (n:=32) (m:=3) (z:=(-16528)) (w:=10998) p57149x2_3 p57149x3_4
private theorem p57149x0_4 : Sum (page 57149) 0 99 (-2397) := join (a:=0) (n:=64) (m:=35) (z:=3133) (w:=(-5530)) p57149x0_2 p57149x2_4
private theorem r57149 : Mixed 57149 57150 := rect_one (certify (K:=172) (blocks:=99) (s:=162) (t:=(-2397)) (by decide +kernel) s57149x0_1 p57149x0_4 (by decide +kernel))
private theorem g57149 : Mixed 57150 57163 := from_sparse (skip_interval (n:=13) (w:=0x20682036021e8100a02019008602) (by decide +kernel))
private theorem s57163x0_1 : Sum (candidate 57163) 1 172 148 := checked (by decide +kernel)
private theorem p57163x0_1 : Sum (page 57163) 0 32 16083 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57163x1_2 : Sum (page 57163) 32 32 (-12963) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57163x0_2 : Sum (page 57163) 0 64 3120 := join (a:=0) (n:=32) (m:=32) (z:=16083) (w:=(-12963)) p57163x0_1 p57163x1_2
private theorem p57163x2_3 : Sum (page 57163) 64 32 (-16508) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57163x3_4 : Sum (page 57163) 96 3 11005 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57163x2_4 : Sum (page 57163) 64 35 (-5503) := join (a:=64) (n:=32) (m:=3) (z:=(-16508)) (w:=11005) p57163x2_3 p57163x3_4
private theorem p57163x0_4 : Sum (page 57163) 0 99 (-2383) := join (a:=0) (n:=64) (m:=35) (z:=3120) (w:=(-5503)) p57163x0_2 p57163x2_4
private theorem r57163 : Mixed 57163 57164 := rect_one (certify (K:=172) (blocks:=99) (s:=148) (t:=(-2383)) (by decide +kernel) s57163x0_1 p57163x0_4 (by decide +kernel))
private theorem g57163 : Mixed 57164 57173 := from_sparse (skip_interval (n:=9) (w:=0x4018080e10058080604) (by decide +kernel))
private theorem s57173x0_1 : Sum (candidate 57173) 1 172 201 := checked (by decide +kernel)
private theorem p57173x0_1 : Sum (page 57173) 0 32 16046 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57173x1_2 : Sum (page 57173) 32 32 (-12944) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57173x0_2 : Sum (page 57173) 0 64 3102 := join (a:=0) (n:=32) (m:=32) (z:=16046) (w:=(-12944)) p57173x0_1 p57173x1_2
private theorem p57173x2_3 : Sum (page 57173) 64 32 (-16538) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57173x3_4 : Sum (page 57173) 96 3 11000 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57173x2_4 : Sum (page 57173) 64 35 (-5538) := join (a:=64) (n:=32) (m:=3) (z:=(-16538)) (w:=11000) p57173x2_3 p57173x3_4
private theorem p57173x0_4 : Sum (page 57173) 0 99 (-2436) := join (a:=0) (n:=64) (m:=35) (z:=3102) (w:=(-5538)) p57173x0_2 p57173x2_4
private theorem r57173 : Mixed 57173 57174 := rect_one (certify (K:=172) (blocks:=99) (s:=201) (t:=(-2436)) (by decide +kernel) s57173x0_1 p57173x0_4 (by decide +kernel))
private theorem g57173 : Mixed 57174 57179 := from_sparse (skip_interval (n:=5) (w:=0x2048203202) (by decide +kernel))
private theorem s57179x0_1 : Sum (candidate 57179) 1 174 144 := checked (by decide +kernel)
private theorem p57179x0_1 : Sum (page 57179) 0 32 16050 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57179x1_2 : Sum (page 57179) 32 32 (-12919) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57179x0_2 : Sum (page 57179) 0 64 3131 := join (a:=0) (n:=32) (m:=32) (z:=16050) (w:=(-12919)) p57179x0_1 p57179x1_2
private theorem p57179x2_3 : Sum (page 57179) 64 32 (-16550) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57179x3_4 : Sum (page 57179) 96 2 9796 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57179x2_4 : Sum (page 57179) 64 34 (-6754) := join (a:=64) (n:=32) (m:=2) (z:=(-16550)) (w:=9796) p57179x2_3 p57179x3_4
private theorem p57179x0_4 : Sum (page 57179) 0 98 (-3623) := join (a:=0) (n:=64) (m:=34) (z:=3131) (w:=(-6754)) p57179x0_2 p57179x2_4
private theorem r57179 : Mixed 57179 57180 := rect_one (certify (K:=174) (blocks:=98) (s:=144) (t:=(-3623)) (by decide +kernel) s57179x0_1 p57179x0_4 (by decide +kernel))
private theorem g57179 : Mixed 57180 57191 := from_sparse (skip_interval (n:=11) (w:=0x80604068080a2001809a604) (by decide +kernel))
private theorem s57191x0_1 : Sum (candidate 57191) 1 174 174 := checked (by decide +kernel)
private theorem p57191x0_1 : Sum (page 57191) 0 32 16084 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57191x1_2 : Sum (page 57191) 32 32 (-12935) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57191x0_2 : Sum (page 57191) 0 64 3149 := join (a:=0) (n:=32) (m:=32) (z:=16084) (w:=(-12935)) p57191x0_1 p57191x1_2
private theorem p57191x2_3 : Sum (page 57191) 64 32 (-16595) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57191x3_4 : Sum (page 57191) 96 2 9793 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57191x2_4 : Sum (page 57191) 64 34 (-6802) := join (a:=64) (n:=32) (m:=2) (z:=(-16595)) (w:=9793) p57191x2_3 p57191x3_4
private theorem p57191x0_4 : Sum (page 57191) 0 98 (-3653) := join (a:=0) (n:=64) (m:=34) (z:=3149) (w:=(-6802)) p57191x0_2 p57191x2_4
private theorem r57191 : Mixed 57191 57192 := rect_one (certify (K:=174) (blocks:=98) (s:=174) (t:=(-3653)) (by decide +kernel) s57191x0_1 p57191x0_4 (by decide +kernel))
private theorem g57191 : Mixed 57192 57193 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s57193x0_1 : Sum (candidate 57193) 1 174 147 := checked (by decide +kernel)
private theorem p57193x0_1 : Sum (page 57193) 0 32 16100 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57193x1_2 : Sum (page 57193) 32 32 (-12936) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57193x0_2 : Sum (page 57193) 0 64 3164 := join (a:=0) (n:=32) (m:=32) (z:=16100) (w:=(-12936)) p57193x0_1 p57193x1_2
private theorem p57193x2_3 : Sum (page 57193) 64 32 (-16585) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57193x3_4 : Sum (page 57193) 96 2 9795 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57193x2_4 : Sum (page 57193) 64 34 (-6790) := join (a:=64) (n:=32) (m:=2) (z:=(-16585)) (w:=9795) p57193x2_3 p57193x3_4
private theorem p57193x0_4 : Sum (page 57193) 0 98 (-3626) := join (a:=0) (n:=64) (m:=34) (z:=3164) (w:=(-6790)) p57193x0_2 p57193x2_4
private theorem r57193 : Mixed 57193 57194 := rect_one (certify (K:=174) (blocks:=98) (s:=147) (t:=(-3626)) (by decide +kernel) s57193x0_1 p57193x0_4 (by decide +kernel))
private theorem g57193 : Mixed 57194 57203 := from_sparse (skip_interval (n:=9) (w:=0x2018405e02038101202) (by decide +kernel))
private theorem s57203x0_1 : Sum (candidate 57203) 1 174 169 := checked (by decide +kernel)
private theorem p57203x0_1 : Sum (page 57203) 0 32 16157 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57203x1_2 : Sum (page 57203) 32 32 (-12980) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57203x0_2 : Sum (page 57203) 0 64 3177 := join (a:=0) (n:=32) (m:=32) (z:=16157) (w:=(-12980)) p57203x0_1 p57203x1_2
private theorem p57203x2_3 : Sum (page 57203) 64 32 (-16608) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57203x3_4 : Sum (page 57203) 96 2 9783 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57203x2_4 : Sum (page 57203) 64 34 (-6825) := join (a:=64) (n:=32) (m:=2) (z:=(-16608)) (w:=9783) p57203x2_3 p57203x3_4
private theorem p57203x0_4 : Sum (page 57203) 0 98 (-3648) := join (a:=0) (n:=64) (m:=34) (z:=3177) (w:=(-6825)) p57203x0_2 p57203x2_4
private theorem r57203 : Mixed 57203 57204 := rect_one (certify (K:=174) (blocks:=98) (s:=169) (t:=(-3648)) (by decide +kernel) s57203x0_1 p57203x0_4 (by decide +kernel))
private theorem g57203 : Mixed 57204 57221 := from_sparse (skip_interval (n:=17) (w:=0x4018083a80028083604038082608018080a04) (by decide +kernel))
private theorem s57221x0_1 : Sum (candidate 57221) 1 174 280 := checked (by decide +kernel)
private theorem p57221x0_1 : Sum (page 57221) 0 32 16112 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57221x1_2 : Sum (page 57221) 32 32 (-13036) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57221x0_2 : Sum (page 57221) 0 64 3076 := join (a:=0) (n:=32) (m:=32) (z:=16112) (w:=(-13036)) p57221x0_1 p57221x1_2
private theorem p57221x2_3 : Sum (page 57221) 64 32 (-16607) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57221x3_4 : Sum (page 57221) 96 2 9772 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57221x2_4 : Sum (page 57221) 64 34 (-6835) := join (a:=64) (n:=32) (m:=2) (z:=(-16607)) (w:=9772) p57221x2_3 p57221x3_4
private theorem p57221x0_4 : Sum (page 57221) 0 98 (-3759) := join (a:=0) (n:=64) (m:=34) (z:=3076) (w:=(-6835)) p57221x0_2 p57221x2_4
private theorem r57221 : Mixed 57221 57222 := rect_one (certify (K:=174) (blocks:=98) (s:=280) (t:=(-3759)) (by decide +kernel) s57221x0_1 p57221x0_4 (by decide +kernel))
private theorem g57221 : Mixed 57222 57223 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s57223x0_1 : Sum (candidate 57223) 1 174 283 := checked (by decide +kernel)
private theorem p57223x0_1 : Sum (page 57223) 0 32 16099 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57223x1_2 : Sum (page 57223) 32 32 (-13042) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57223x0_2 : Sum (page 57223) 0 64 3057 := join (a:=0) (n:=32) (m:=32) (z:=16099) (w:=(-13042)) p57223x0_1 p57223x1_2
private theorem p57223x2_3 : Sum (page 57223) 64 32 (-16588) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57223x3_4 : Sum (page 57223) 96 2 9769 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57223x2_4 : Sum (page 57223) 64 34 (-6819) := join (a:=64) (n:=32) (m:=2) (z:=(-16588)) (w:=9769) p57223x2_3 p57223x3_4
private theorem p57223x0_4 : Sum (page 57223) 0 98 (-3762) := join (a:=0) (n:=64) (m:=34) (z:=3057) (w:=(-6819)) p57223x0_2 p57223x2_4
private theorem r57223 : Mixed 57223 57224 := rect_one (certify (K:=174) (blocks:=98) (s:=283) (t:=(-3762)) (by decide +kernel) s57223x0_1 p57223x0_4 (by decide +kernel))
private theorem g57223 : Mixed 57224 57241 := from_sparse (skip_interval (n:=17) (w:=0x8038080604028085610048092e042c8080608) (by decide +kernel))
private theorem s57241x0_1 : Sum (candidate 57241) 1 174 206 := checked (by decide +kernel)
private theorem p57241x0_1 : Sum (page 57241) 0 32 16079 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57241x1_2 : Sum (page 57241) 32 32 (-12958) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57241x0_2 : Sum (page 57241) 0 64 3121 := join (a:=0) (n:=32) (m:=32) (z:=16079) (w:=(-12958)) p57241x0_1 p57241x1_2
private theorem p57241x2_3 : Sum (page 57241) 64 32 (-16586) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57241x3_4 : Sum (page 57241) 96 2 9780 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57241x2_4 : Sum (page 57241) 64 34 (-6806) := join (a:=64) (n:=32) (m:=2) (z:=(-16586)) (w:=9780) p57241x2_3 p57241x3_4
private theorem p57241x0_4 : Sum (page 57241) 0 98 (-3685) := join (a:=0) (n:=64) (m:=34) (z:=3121) (w:=(-6806)) p57241x0_2 p57241x2_4
private theorem r57241 : Mixed 57241 57242 := rect_one (certify (K:=174) (blocks:=98) (s:=206) (t:=(-3685)) (by decide +kernel) s57241x0_1 p57241x0_4 (by decide +kernel))
private theorem g57241 : Mixed 57242 57251 := from_sparse (skip_interval (n:=9) (w:=0x2048802602028100602) (by decide +kernel))
private theorem s57251x0_1 : Sum (candidate 57251) 1 174 272 := checked (by decide +kernel)
private theorem p57251x0_1 : Sum (page 57251) 0 32 16061 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57251x1_2 : Sum (page 57251) 32 32 (-13004) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57251x0_2 : Sum (page 57251) 0 64 3057 := join (a:=0) (n:=32) (m:=32) (z:=16061) (w:=(-13004)) p57251x0_1 p57251x1_2
private theorem p57251x2_3 : Sum (page 57251) 64 32 (-16591) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57251x3_4 : Sum (page 57251) 96 2 9783 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57251x2_4 : Sum (page 57251) 64 34 (-6808) := join (a:=64) (n:=32) (m:=2) (z:=(-16591)) (w:=9783) p57251x2_3 p57251x3_4
private theorem p57251x0_4 : Sum (page 57251) 0 98 (-3751) := join (a:=0) (n:=64) (m:=34) (z:=3057) (w:=(-6808)) p57251x0_2 p57251x2_4
private theorem r57251 : Mixed 57251 57252 := rect_one (certify (K:=174) (blocks:=98) (s:=272) (t:=(-3751)) (by decide +kernel) s57251x0_1 p57251x0_4 (by decide +kernel))
private theorem g57251 : Mixed 57252 57259 := from_sparse (skip_interval (n:=7) (w:=0x83e08018080e04) (by decide +kernel))
private theorem s57259x0_1 : Sum (candidate 57259) 1 174 261 := checked (by decide +kernel)
private theorem p57259x0_1 : Sum (page 57259) 0 32 15999 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57259x1_2 : Sum (page 57259) 32 32 (-12955) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57259x0_2 : Sum (page 57259) 0 64 3044 := join (a:=0) (n:=32) (m:=32) (z:=15999) (w:=(-12955)) p57259x0_1 p57259x1_2
private theorem p57259x2_3 : Sum (page 57259) 64 32 (-16567) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57259x3_4 : Sum (page 57259) 96 2 9783 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57259x2_4 : Sum (page 57259) 64 34 (-6784) := join (a:=64) (n:=32) (m:=2) (z:=(-16567)) (w:=9783) p57259x2_3 p57259x3_4
private theorem p57259x0_4 : Sum (page 57259) 0 98 (-3740) := join (a:=0) (n:=64) (m:=34) (z:=3044) (w:=(-6784)) p57259x0_2 p57259x2_4
private theorem r57259 : Mixed 57259 57260 := rect_one (certify (K:=174) (blocks:=98) (s:=261) (t:=(-3740)) (by decide +kernel) s57259x0_1 p57259x0_4 (by decide +kernel))
private theorem g57259 : Mixed 57260 57269 := from_sparse (skip_interval (n:=9) (w:=0x4288080a10568080604) (by decide +kernel))
private theorem s57269x0_1 : Sum (candidate 57269) 1 174 195 := checked (by decide +kernel)
private theorem p57269x0_1 : Sum (page 57269) 0 32 16078 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57269x1_2 : Sum (page 57269) 32 32 (-12945) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57269x0_2 : Sum (page 57269) 0 64 3133 := join (a:=0) (n:=32) (m:=32) (z:=16078) (w:=(-12945)) p57269x0_1 p57269x1_2
private theorem p57269x2_3 : Sum (page 57269) 64 32 (-16586) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57269x3_4 : Sum (page 57269) 96 2 9779 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57269x2_4 : Sum (page 57269) 64 34 (-6807) := join (a:=64) (n:=32) (m:=2) (z:=(-16586)) (w:=9779) p57269x2_3 p57269x3_4
private theorem p57269x0_4 : Sum (page 57269) 0 98 (-3674) := join (a:=0) (n:=64) (m:=34) (z:=3133) (w:=(-6807)) p57269x0_2 p57269x2_4
private theorem r57269 : Mixed 57269 57270 := rect_one (certify (K:=174) (blocks:=98) (s:=195) (t:=(-3674)) (by decide +kernel) s57269x0_1 p57269x0_4 (by decide +kernel))
private theorem g57269 : Mixed 57270 57271 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s57271x0_1 : Sum (candidate 57271) 1 173 254 := checked (by decide +kernel)
private theorem p57271x0_1 : Sum (page 57271) 0 32 16060 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57271x1_2 : Sum (page 57271) 32 32 (-12962) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57271x0_2 : Sum (page 57271) 0 64 3098 := join (a:=0) (n:=32) (m:=32) (z:=16060) (w:=(-12962)) p57271x0_1 p57271x1_2
private theorem p57271x2_3 : Sum (page 57271) 64 32 (-16589) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57271x3_4 : Sum (page 57271) 96 2 9778 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57271x2_4 : Sum (page 57271) 64 34 (-6811) := join (a:=64) (n:=32) (m:=2) (z:=(-16589)) (w:=9778) p57271x2_3 p57271x3_4
private theorem p57271x0_4 : Sum (page 57271) 0 98 (-3713) := join (a:=0) (n:=64) (m:=34) (z:=3098) (w:=(-6811)) p57271x0_2 p57271x2_4
private theorem r57271 : Mixed 57271 57272 := rect_one (certify (K:=173) (blocks:=98) (s:=254) (t:=(-3713)) (by decide +kernel) s57271x0_1 p57271x0_4 (by decide +kernel))
private theorem g57271 : Mixed 57272 57283 := from_sparse (skip_interval (n:=11) (w:=0x94e400180816040c8080608) (by decide +kernel))
private theorem s57283x0_1 : Sum (candidate 57283) 1 173 226 := checked (by decide +kernel)
private theorem p57283x0_1 : Sum (page 57283) 0 32 16082 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57283x1_2 : Sum (page 57283) 32 32 (-12968) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57283x0_2 : Sum (page 57283) 0 64 3114 := join (a:=0) (n:=32) (m:=32) (z:=16082) (w:=(-12968)) p57283x0_1 p57283x1_2
private theorem p57283x2_3 : Sum (page 57283) 64 32 (-16579) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57283x3_4 : Sum (page 57283) 96 2 9780 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57283x2_4 : Sum (page 57283) 64 34 (-6799) := join (a:=64) (n:=32) (m:=2) (z:=(-16579)) (w:=9780) p57283x2_3 p57283x3_4
private theorem p57283x0_4 : Sum (page 57283) 0 98 (-3685) := join (a:=0) (n:=64) (m:=34) (z:=3114) (w:=(-6799)) p57283x0_2 p57283x2_4
private theorem r57283 : Mixed 57283 57284 := rect_one (certify (K:=173) (blocks:=98) (s:=226) (t:=(-3685)) (by decide +kernel) s57283x0_1 p57283x0_4 (by decide +kernel))
private theorem g57283 : Mixed 57284 57287 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s57287x0_1 : Sum (candidate 57287) 1 173 208 := checked (by decide +kernel)
private theorem p57287x0_1 : Sum (page 57287) 0 32 16077 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57287x1_2 : Sum (page 57287) 32 32 (-12968) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57287x0_2 : Sum (page 57287) 0 64 3109 := join (a:=0) (n:=32) (m:=32) (z:=16077) (w:=(-12968)) p57287x0_1 p57287x1_2
private theorem p57287x2_3 : Sum (page 57287) 64 32 (-16560) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57287x3_4 : Sum (page 57287) 96 2 9784 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57287x2_4 : Sum (page 57287) 64 34 (-6776) := join (a:=64) (n:=32) (m:=2) (z:=(-16560)) (w:=9784) p57287x2_3 p57287x3_4
private theorem p57287x0_4 : Sum (page 57287) 0 98 (-3667) := join (a:=0) (n:=64) (m:=34) (z:=3109) (w:=(-6776)) p57287x0_2 p57287x2_4
private theorem r57287 : Mixed 57287 57288 := rect_one (certify (K:=173) (blocks:=98) (s:=208) (t:=(-3667)) (by decide +kernel) s57287x0_1 p57287x0_4 (by decide +kernel))
private theorem g57287 : Mixed 57288 57301 := from_sparse (skip_interval (n:=13) (w:=0x4058080610028082e04018087608) (by decide +kernel))
private theorem s57301x0_1 : Sum (candidate 57301) 1 173 125 := checked (by decide +kernel)
private theorem p57301x0_1 : Sum (page 57301) 0 32 16064 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57301x1_2 : Sum (page 57301) 32 32 (-12935) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57301x0_2 : Sum (page 57301) 0 64 3129 := join (a:=0) (n:=32) (m:=32) (z:=16064) (w:=(-12935)) p57301x0_1 p57301x1_2
private theorem p57301x2_3 : Sum (page 57301) 64 32 (-16489) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57301x3_4 : Sum (page 57301) 96 2 9776 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57301x2_4 : Sum (page 57301) 64 34 (-6713) := join (a:=64) (n:=32) (m:=2) (z:=(-16489)) (w:=9776) p57301x2_3 p57301x3_4
private theorem p57301x0_4 : Sum (page 57301) 0 98 (-3584) := join (a:=0) (n:=64) (m:=34) (z:=3129) (w:=(-6713)) p57301x0_2 p57301x2_4
private theorem r57301 : Mixed 57301 57302 := rect_one (certify (K:=173) (blocks:=98) (s:=125) (t:=(-3584)) (by decide +kernel) s57301x0_1 p57301x0_4 (by decide +kernel))
private theorem g57301 : Mixed 57302 57329 := from_sparse (skip_interval (n:=27) (w:=0x4006020c8100e020d8203e0206810060212881be02018102202028201202) (by decide +kernel))
private theorem s57329x0_1 : Sum (candidate 57329) 1 173 82 := checked (by decide +kernel)
private theorem p57329x0_1 : Sum (page 57329) 0 32 16057 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57329x1_2 : Sum (page 57329) 32 32 (-12929) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57329x0_2 : Sum (page 57329) 0 64 3128 := join (a:=0) (n:=32) (m:=32) (z:=16057) (w:=(-12929)) p57329x0_1 p57329x1_2
private theorem p57329x2_3 : Sum (page 57329) 64 32 (-16453) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57329x3_4 : Sum (page 57329) 96 2 9784 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57329x2_4 : Sum (page 57329) 64 34 (-6669) := join (a:=64) (n:=32) (m:=2) (z:=(-16453)) (w:=9784) p57329x2_3 p57329x3_4
private theorem p57329x0_4 : Sum (page 57329) 0 98 (-3541) := join (a:=0) (n:=64) (m:=34) (z:=3128) (w:=(-6669)) p57329x0_2 p57329x2_4
private theorem r57329 : Mixed 57329 57330 := rect_one (certify (K:=173) (blocks:=98) (s:=82) (t:=(-3541)) (by decide +kernel) s57329x0_1 p57329x0_4 (by decide +kernel))
private theorem g57329 : Mixed 57330 57331 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s57331x0_1 : Sum (candidate 57331) 1 173 76 := checked (by decide +kernel)
private theorem p57331x0_1 : Sum (page 57331) 0 32 16078 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57331x1_2 : Sum (page 57331) 32 32 (-12916) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57331x0_2 : Sum (page 57331) 0 64 3162 := join (a:=0) (n:=32) (m:=32) (z:=16078) (w:=(-12916)) p57331x0_1 p57331x1_2
private theorem p57331x2_3 : Sum (page 57331) 64 32 (-16482) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57331x3_4 : Sum (page 57331) 96 2 9785 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57331x2_4 : Sum (page 57331) 64 34 (-6697) := join (a:=64) (n:=32) (m:=2) (z:=(-16482)) (w:=9785) p57331x2_3 p57331x3_4
private theorem p57331x0_4 : Sum (page 57331) 0 98 (-3535) := join (a:=0) (n:=64) (m:=34) (z:=3162) (w:=(-6697)) p57331x0_2 p57331x2_4
private theorem r57331 : Mixed 57331 57332 := rect_one (certify (K:=173) (blocks:=98) (s:=76) (t:=(-3535)) (by decide +kernel) s57331x0_1 p57331x0_4 (by decide +kernel))
private theorem g57331 : Mixed 57332 57347 := from_sparse (skip_interval (n:=15) (w:=0x80607058082204048080e08028080604) (by decide +kernel))
private theorem s57347x0_1 : Sum (candidate 57347) 1 173 93 := checked (by decide +kernel)
private theorem p57347x0_1 : Sum (page 57347) 0 32 16028 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57347x1_2 : Sum (page 57347) 32 32 (-12928) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57347x0_2 : Sum (page 57347) 0 64 3100 := join (a:=0) (n:=32) (m:=32) (z:=16028) (w:=(-12928)) p57347x0_1 p57347x1_2
private theorem p57347x2_3 : Sum (page 57347) 64 32 (-16434) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57347x3_4 : Sum (page 57347) 96 2 9782 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57347x2_4 : Sum (page 57347) 64 34 (-6652) := join (a:=64) (n:=32) (m:=2) (z:=(-16434)) (w:=9782) p57347x2_3 p57347x3_4
private theorem p57347x0_4 : Sum (page 57347) 0 98 (-3552) := join (a:=0) (n:=64) (m:=34) (z:=3100) (w:=(-6652)) p57347x0_2 p57347x2_4
private theorem r57347 : Mixed 57347 57348 := rect_one (certify (K:=173) (blocks:=98) (s:=93) (t:=(-3552)) (by decide +kernel) s57347x0_1 p57347x0_4 (by decide +kernel))
private theorem g57347 : Mixed 57348 57349 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem h0_1 : Mixed 56897 56898 := r56897
private theorem h1_2 : Mixed 56898 56909 := g56897
private theorem h2_3 : Mixed 56909 56910 := r56909
private theorem h1_3 : Mixed 56898 56910 := mixed_join (b:=56909) h1_2 h2_3
private theorem h0_3 : Mixed 56897 56910 := mixed_join (b:=56898) h0_1 h1_3
private theorem h3_4 : Mixed 56910 56911 := g56909
private theorem h4_5 : Mixed 56911 56912 := r56911
private theorem h5_6 : Mixed 56912 56921 := g56911
private theorem h4_6 : Mixed 56911 56921 := mixed_join (b:=56912) h4_5 h5_6
private theorem h3_6 : Mixed 56910 56921 := mixed_join (b:=56911) h3_4 h4_6
private theorem h0_6 : Mixed 56897 56921 := mixed_join (b:=56910) h0_3 h3_6
private theorem h6_7 : Mixed 56921 56922 := r56921
private theorem h7_8 : Mixed 56922 56923 := g56921
private theorem h8_9 : Mixed 56923 56924 := r56923
private theorem h7_9 : Mixed 56922 56924 := mixed_join (b:=56923) h7_8 h8_9
private theorem h6_9 : Mixed 56921 56924 := mixed_join (b:=56922) h6_7 h7_9
private theorem h9_10 : Mixed 56924 56929 := g56923
private theorem h10_11 : Mixed 56929 56930 := r56929
private theorem h11_12 : Mixed 56930 56941 := g56929
private theorem h10_12 : Mixed 56929 56941 := mixed_join (b:=56930) h10_11 h11_12
private theorem h9_12 : Mixed 56924 56941 := mixed_join (b:=56929) h9_10 h10_12
private theorem h6_12 : Mixed 56921 56941 := mixed_join (b:=56924) h6_9 h9_12
private theorem h0_12 : Mixed 56897 56941 := mixed_join (b:=56921) h0_6 h6_12
private theorem h12_13 : Mixed 56941 56942 := r56941
private theorem h13_14 : Mixed 56942 56951 := g56941
private theorem h14_15 : Mixed 56951 56952 := r56951
private theorem h13_15 : Mixed 56942 56952 := mixed_join (b:=56951) h13_14 h14_15
private theorem h12_15 : Mixed 56941 56952 := mixed_join (b:=56942) h12_13 h13_15
private theorem h15_16 : Mixed 56952 56957 := g56951
private theorem h16_17 : Mixed 56957 56958 := r56957
private theorem h17_18 : Mixed 56958 56963 := g56957
private theorem h16_18 : Mixed 56957 56963 := mixed_join (b:=56958) h16_17 h17_18
private theorem h15_18 : Mixed 56952 56963 := mixed_join (b:=56957) h15_16 h16_18
private theorem h12_18 : Mixed 56941 56963 := mixed_join (b:=56952) h12_15 h15_18
private theorem h18_19 : Mixed 56963 56964 := r56963
private theorem h19_20 : Mixed 56964 56983 := g56963
private theorem h20_21 : Mixed 56983 56984 := r56983
private theorem h19_21 : Mixed 56964 56984 := mixed_join (b:=56983) h19_20 h20_21
private theorem h18_21 : Mixed 56963 56984 := mixed_join (b:=56964) h18_19 h19_21
private theorem h21_22 : Mixed 56984 56989 := g56983
private theorem h22_23 : Mixed 56989 56990 := r56989
private theorem h23_24 : Mixed 56990 56993 := g56989
private theorem h22_24 : Mixed 56989 56993 := mixed_join (b:=56990) h22_23 h23_24
private theorem h21_24 : Mixed 56984 56993 := mixed_join (b:=56989) h21_22 h22_24
private theorem h18_24 : Mixed 56963 56993 := mixed_join (b:=56984) h18_21 h21_24
private theorem h12_24 : Mixed 56941 56993 := mixed_join (b:=56963) h12_18 h18_24
private theorem h0_24 : Mixed 56897 56993 := mixed_join (b:=56941) h0_12 h12_24
private theorem h24_25 : Mixed 56993 56994 := r56993
private theorem h25_26 : Mixed 56994 56999 := g56993
private theorem h26_27 : Mixed 56999 57000 := r56999
private theorem h25_27 : Mixed 56994 57000 := mixed_join (b:=56999) h25_26 h26_27
private theorem h24_27 : Mixed 56993 57000 := mixed_join (b:=56994) h24_25 h25_27
private theorem h27_28 : Mixed 57000 57037 := g56999
private theorem h28_29 : Mixed 57037 57038 := r57037
private theorem h29_30 : Mixed 57038 57041 := g57037
private theorem h28_30 : Mixed 57037 57041 := mixed_join (b:=57038) h28_29 h29_30
private theorem h27_30 : Mixed 57000 57041 := mixed_join (b:=57037) h27_28 h28_30
private theorem h24_30 : Mixed 56993 57041 := mixed_join (b:=57000) h24_27 h27_30
private theorem h30_31 : Mixed 57041 57042 := r57041
private theorem h31_32 : Mixed 57042 57047 := g57041
private theorem h32_33 : Mixed 57047 57048 := r57047
private theorem h31_33 : Mixed 57042 57048 := mixed_join (b:=57047) h31_32 h32_33
private theorem h30_33 : Mixed 57041 57048 := mixed_join (b:=57042) h30_31 h31_33
private theorem h33_34 : Mixed 57048 57059 := g57047
private theorem h34_35 : Mixed 57059 57060 := r57059
private theorem h35_36 : Mixed 57060 57073 := g57059
private theorem h34_36 : Mixed 57059 57073 := mixed_join (b:=57060) h34_35 h35_36
private theorem h33_36 : Mixed 57048 57073 := mixed_join (b:=57059) h33_34 h34_36
private theorem h30_36 : Mixed 57041 57073 := mixed_join (b:=57048) h30_33 h33_36
private theorem h24_36 : Mixed 56993 57073 := mixed_join (b:=57041) h24_30 h30_36
private theorem h36_37 : Mixed 57073 57074 := r57073
private theorem h37_38 : Mixed 57074 57077 := g57073
private theorem h38_39 : Mixed 57077 57078 := r57077
private theorem h37_39 : Mixed 57074 57078 := mixed_join (b:=57077) h37_38 h38_39
private theorem h36_39 : Mixed 57073 57078 := mixed_join (b:=57074) h36_37 h37_39
private theorem h39_40 : Mixed 57078 57089 := g57077
private theorem h40_41 : Mixed 57089 57090 := r57089
private theorem h41_42 : Mixed 57090 57097 := g57089
private theorem h40_42 : Mixed 57089 57097 := mixed_join (b:=57090) h40_41 h41_42
private theorem h39_42 : Mixed 57078 57097 := mixed_join (b:=57089) h39_40 h40_42
private theorem h36_42 : Mixed 57073 57097 := mixed_join (b:=57078) h36_39 h39_42
private theorem h42_43 : Mixed 57097 57098 := r57097
private theorem h43_44 : Mixed 57098 57107 := g57097
private theorem h44_45 : Mixed 57107 57108 := r57107
private theorem h43_45 : Mixed 57098 57108 := mixed_join (b:=57107) h43_44 h44_45
private theorem h42_45 : Mixed 57097 57108 := mixed_join (b:=57098) h42_43 h43_45
private theorem h45_46 : Mixed 57108 57119 := g57107
private theorem h46_47 : Mixed 57119 57120 := r57119
private theorem h47_48 : Mixed 57120 57121 := g57119
private theorem h46_48 : Mixed 57119 57121 := mixed_join (b:=57120) h46_47 h47_48
private theorem h45_48 : Mixed 57108 57121 := mixed_join (b:=57119) h45_46 h46_48
private theorem h42_48 : Mixed 57097 57121 := mixed_join (b:=57108) h42_45 h45_48
private theorem h36_48 : Mixed 57073 57121 := mixed_join (b:=57097) h36_42 h42_48
private theorem h24_48 : Mixed 56993 57121 := mixed_join (b:=57073) h24_36 h36_48
private theorem h0_48 : Mixed 56897 57121 := mixed_join (b:=56993) h0_24 h24_48
private theorem h48_49 : Mixed 57121 57122 := r57121
private theorem h49_50 : Mixed 57122 57131 := g57121
private theorem h50_51 : Mixed 57131 57132 := r57131
private theorem h49_51 : Mixed 57122 57132 := mixed_join (b:=57131) h49_50 h50_51
private theorem h48_51 : Mixed 57121 57132 := mixed_join (b:=57122) h48_49 h49_51
private theorem h51_52 : Mixed 57132 57139 := g57131
private theorem h52_53 : Mixed 57139 57140 := r57139
private theorem h53_54 : Mixed 57140 57143 := g57139
private theorem h52_54 : Mixed 57139 57143 := mixed_join (b:=57140) h52_53 h53_54
private theorem h51_54 : Mixed 57132 57143 := mixed_join (b:=57139) h51_52 h52_54
private theorem h48_54 : Mixed 57121 57143 := mixed_join (b:=57132) h48_51 h51_54
private theorem h54_55 : Mixed 57143 57144 := r57143
private theorem h55_56 : Mixed 57144 57149 := g57143
private theorem h56_57 : Mixed 57149 57150 := r57149
private theorem h55_57 : Mixed 57144 57150 := mixed_join (b:=57149) h55_56 h56_57
private theorem h54_57 : Mixed 57143 57150 := mixed_join (b:=57144) h54_55 h55_57
private theorem h57_58 : Mixed 57150 57163 := g57149
private theorem h58_59 : Mixed 57163 57164 := r57163
private theorem h59_60 : Mixed 57164 57173 := g57163
private theorem h58_60 : Mixed 57163 57173 := mixed_join (b:=57164) h58_59 h59_60
private theorem h57_60 : Mixed 57150 57173 := mixed_join (b:=57163) h57_58 h58_60
private theorem h54_60 : Mixed 57143 57173 := mixed_join (b:=57150) h54_57 h57_60
private theorem h48_60 : Mixed 57121 57173 := mixed_join (b:=57143) h48_54 h54_60
private theorem h60_61 : Mixed 57173 57174 := r57173
private theorem h61_62 : Mixed 57174 57179 := g57173
private theorem h62_63 : Mixed 57179 57180 := r57179
private theorem h61_63 : Mixed 57174 57180 := mixed_join (b:=57179) h61_62 h62_63
private theorem h60_63 : Mixed 57173 57180 := mixed_join (b:=57174) h60_61 h61_63
private theorem h63_64 : Mixed 57180 57191 := g57179
private theorem h64_65 : Mixed 57191 57192 := r57191
private theorem h65_66 : Mixed 57192 57193 := g57191
private theorem h64_66 : Mixed 57191 57193 := mixed_join (b:=57192) h64_65 h65_66
private theorem h63_66 : Mixed 57180 57193 := mixed_join (b:=57191) h63_64 h64_66
private theorem h60_66 : Mixed 57173 57193 := mixed_join (b:=57180) h60_63 h63_66
private theorem h66_67 : Mixed 57193 57194 := r57193
private theorem h67_68 : Mixed 57194 57203 := g57193
private theorem h68_69 : Mixed 57203 57204 := r57203
private theorem h67_69 : Mixed 57194 57204 := mixed_join (b:=57203) h67_68 h68_69
private theorem h66_69 : Mixed 57193 57204 := mixed_join (b:=57194) h66_67 h67_69
private theorem h69_70 : Mixed 57204 57221 := g57203
private theorem h70_71 : Mixed 57221 57222 := r57221
private theorem h71_72 : Mixed 57222 57223 := g57221
private theorem h70_72 : Mixed 57221 57223 := mixed_join (b:=57222) h70_71 h71_72
private theorem h69_72 : Mixed 57204 57223 := mixed_join (b:=57221) h69_70 h70_72
private theorem h66_72 : Mixed 57193 57223 := mixed_join (b:=57204) h66_69 h69_72
private theorem h60_72 : Mixed 57173 57223 := mixed_join (b:=57193) h60_66 h66_72
private theorem h48_72 : Mixed 57121 57223 := mixed_join (b:=57173) h48_60 h60_72
private theorem h72_73 : Mixed 57223 57224 := r57223
private theorem h73_74 : Mixed 57224 57241 := g57223
private theorem h74_75 : Mixed 57241 57242 := r57241
private theorem h73_75 : Mixed 57224 57242 := mixed_join (b:=57241) h73_74 h74_75
private theorem h72_75 : Mixed 57223 57242 := mixed_join (b:=57224) h72_73 h73_75
private theorem h75_76 : Mixed 57242 57251 := g57241
private theorem h76_77 : Mixed 57251 57252 := r57251
private theorem h77_78 : Mixed 57252 57259 := g57251
private theorem h76_78 : Mixed 57251 57259 := mixed_join (b:=57252) h76_77 h77_78
private theorem h75_78 : Mixed 57242 57259 := mixed_join (b:=57251) h75_76 h76_78
private theorem h72_78 : Mixed 57223 57259 := mixed_join (b:=57242) h72_75 h75_78
private theorem h78_79 : Mixed 57259 57260 := r57259
private theorem h79_80 : Mixed 57260 57269 := g57259
private theorem h80_81 : Mixed 57269 57270 := r57269
private theorem h79_81 : Mixed 57260 57270 := mixed_join (b:=57269) h79_80 h80_81
private theorem h78_81 : Mixed 57259 57270 := mixed_join (b:=57260) h78_79 h79_81
private theorem h81_82 : Mixed 57270 57271 := g57269
private theorem h82_83 : Mixed 57271 57272 := r57271
private theorem h83_84 : Mixed 57272 57283 := g57271
private theorem h82_84 : Mixed 57271 57283 := mixed_join (b:=57272) h82_83 h83_84
private theorem h81_84 : Mixed 57270 57283 := mixed_join (b:=57271) h81_82 h82_84
private theorem h78_84 : Mixed 57259 57283 := mixed_join (b:=57270) h78_81 h81_84
private theorem h72_84 : Mixed 57223 57283 := mixed_join (b:=57259) h72_78 h78_84
private theorem h84_85 : Mixed 57283 57284 := r57283
private theorem h85_86 : Mixed 57284 57287 := g57283
private theorem h86_87 : Mixed 57287 57288 := r57287
private theorem h85_87 : Mixed 57284 57288 := mixed_join (b:=57287) h85_86 h86_87
private theorem h84_87 : Mixed 57283 57288 := mixed_join (b:=57284) h84_85 h85_87
private theorem h87_88 : Mixed 57288 57301 := g57287
private theorem h88_89 : Mixed 57301 57302 := r57301
private theorem h89_90 : Mixed 57302 57329 := g57301
private theorem h88_90 : Mixed 57301 57329 := mixed_join (b:=57302) h88_89 h89_90
private theorem h87_90 : Mixed 57288 57329 := mixed_join (b:=57301) h87_88 h88_90
private theorem h84_90 : Mixed 57283 57329 := mixed_join (b:=57288) h84_87 h87_90
private theorem h90_91 : Mixed 57329 57330 := r57329
private theorem h91_92 : Mixed 57330 57331 := g57329
private theorem h92_93 : Mixed 57331 57332 := r57331
private theorem h91_93 : Mixed 57330 57332 := mixed_join (b:=57331) h91_92 h92_93
private theorem h90_93 : Mixed 57329 57332 := mixed_join (b:=57330) h90_91 h91_93
private theorem h93_94 : Mixed 57332 57347 := g57331
private theorem h94_95 : Mixed 57347 57348 := r57347
private theorem h95_96 : Mixed 57348 57349 := g57347
private theorem h94_96 : Mixed 57347 57349 := mixed_join (b:=57348) h94_95 h95_96
private theorem h93_96 : Mixed 57332 57349 := mixed_join (b:=57347) h93_94 h94_96
private theorem h90_96 : Mixed 57329 57349 := mixed_join (b:=57332) h90_93 h93_96
private theorem h84_96 : Mixed 57283 57349 := mixed_join (b:=57329) h84_90 h90_96
private theorem h72_96 : Mixed 57223 57349 := mixed_join (b:=57283) h72_84 h84_96
private theorem h48_96 : Mixed 57121 57349 := mixed_join (b:=57223) h48_72 h72_96
private theorem h0_96 : Mixed 56897 57349 := mixed_join (b:=57121) h0_48 h48_96
public theorem rows : Mixed 56897 57349 := h0_96
end ButheNumeric.Rect.RectGroup122
