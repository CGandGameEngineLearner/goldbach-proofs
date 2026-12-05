module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup040
private theorem s15991x0_1 : Sum (candidate 15991) 1 192 (-2817) := checked (by decide +kernel)
private theorem s15991x1_2 : Sum (candidate 15991) 193 136 1212 := checked (by decide +kernel)
private theorem s15991x0_2 : Sum (candidate 15991) 1 328 (-1605) := join (a:=1) (n:=192) (m:=136) (z:=(-2817)) (w:=1212) s15991x0_1 s15991x1_2
private theorem p15991x0_1 : Sum (page 15991) 0 32 57610 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15991x1_2 : Sum (page 15991) 32 32 (-46444) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15991x2_3 : Sum (page 15991) 64 32 (-59255) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15991x1_3 : Sum (page 15991) 32 64 (-105699) := join (a:=32) (n:=32) (m:=32) (z:=(-46444)) (w:=(-59255)) p15991x1_2 p15991x2_3
private theorem p15991x0_3 : Sum (page 15991) 0 96 (-48089) := join (a:=0) (n:=32) (m:=64) (z:=57610) (w:=(-105699)) p15991x0_1 p15991x1_3
private theorem p15991x3_4 : Sum (page 15991) 96 32 42043 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15991x4_5 : Sum (page 15991) 128 32 6255 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15991x5_6 : Sum (page 15991) 160 26 17469 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15991x4_6 : Sum (page 15991) 128 58 23724 := join (a:=128) (n:=32) (m:=26) (z:=6255) (w:=17469) p15991x4_5 p15991x5_6
private theorem p15991x3_6 : Sum (page 15991) 96 90 65767 := join (a:=96) (n:=32) (m:=58) (z:=42043) (w:=23724) p15991x3_4 p15991x4_6
private theorem p15991x0_6 : Sum (page 15991) 0 186 17678 := join (a:=0) (n:=96) (m:=90) (z:=(-48089)) (w:=65767) p15991x0_3 p15991x3_6
private theorem r15991 : Mixed 15991 15992 := rect_one (certify (K:=328) (blocks:=186) (s:=(-1605)) (t:=17678) (by decide +kernel) s15991x0_2 p15991x0_6 (by decide +kernel))
private theorem g15991 : Mixed 15992 16001 := from_sparse (skip_interval (n:=9) (w:=0x7d018082204028081208) (by decide +kernel))
private theorem s16001x0_1 : Sum (candidate 16001) 1 192 (-2667) := checked (by decide +kernel)
private theorem s16001x1_2 : Sum (candidate 16001) 193 136 1243 := checked (by decide +kernel)
private theorem s16001x0_2 : Sum (candidate 16001) 1 328 (-1424) := join (a:=1) (n:=192) (m:=136) (z:=(-2667)) (w:=1243) s16001x0_1 s16001x1_2
private theorem p16001x0_1 : Sum (page 16001) 0 32 57505 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16001x1_2 : Sum (page 16001) 32 32 (-46408) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16001x2_3 : Sum (page 16001) 64 32 (-59248) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16001x1_3 : Sum (page 16001) 32 64 (-105656) := join (a:=32) (n:=32) (m:=32) (z:=(-46408)) (w:=(-59248)) p16001x1_2 p16001x2_3
private theorem p16001x0_3 : Sum (page 16001) 0 96 (-48151) := join (a:=0) (n:=32) (m:=64) (z:=57505) (w:=(-105656)) p16001x0_1 p16001x1_3
private theorem p16001x3_4 : Sum (page 16001) 96 32 42026 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16001x4_5 : Sum (page 16001) 128 32 6221 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16001x5_6 : Sum (page 16001) 160 26 17401 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16001x4_6 : Sum (page 16001) 128 58 23622 := join (a:=128) (n:=32) (m:=26) (z:=6221) (w:=17401) p16001x4_5 p16001x5_6
private theorem p16001x3_6 : Sum (page 16001) 96 90 65648 := join (a:=96) (n:=32) (m:=58) (z:=42026) (w:=23622) p16001x3_4 p16001x4_6
private theorem p16001x0_6 : Sum (page 16001) 0 186 17497 := join (a:=0) (n:=96) (m:=90) (z:=(-48151)) (w:=65648) p16001x0_3 p16001x3_6
private theorem r16001 : Mixed 16001 16002 := rect_one (certify (K:=328) (blocks:=186) (s:=(-1424)) (t:=17497) (by decide +kernel) s16001x0_2 p16001x0_6 (by decide +kernel))
private theorem g16001 : Mixed 16002 16007 := from_sparse (skip_interval (n:=5) (w:=0x2018101a02) (by decide +kernel))
private theorem s16007x0_1 : Sum (candidate 16007) 1 192 (-2836) := checked (by decide +kernel)
private theorem s16007x1_2 : Sum (candidate 16007) 193 136 1222 := checked (by decide +kernel)
private theorem s16007x0_2 : Sum (candidate 16007) 1 328 (-1614) := join (a:=1) (n:=192) (m:=136) (z:=(-2836)) (w:=1222) s16007x0_1 s16007x1_2
private theorem p16007x0_1 : Sum (page 16007) 0 32 57503 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16007x1_2 : Sum (page 16007) 32 32 (-46321) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16007x2_3 : Sum (page 16007) 64 32 (-59244) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16007x1_3 : Sum (page 16007) 32 64 (-105565) := join (a:=32) (n:=32) (m:=32) (z:=(-46321)) (w:=(-59244)) p16007x1_2 p16007x2_3
private theorem p16007x0_3 : Sum (page 16007) 0 96 (-48062) := join (a:=0) (n:=32) (m:=64) (z:=57503) (w:=(-105565)) p16007x0_1 p16007x1_3
private theorem p16007x3_4 : Sum (page 16007) 96 32 42030 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16007x4_5 : Sum (page 16007) 128 32 6275 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16007x5_6 : Sum (page 16007) 160 26 17444 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16007x4_6 : Sum (page 16007) 128 58 23719 := join (a:=128) (n:=32) (m:=26) (z:=6275) (w:=17444) p16007x4_5 p16007x5_6
private theorem p16007x3_6 : Sum (page 16007) 96 90 65749 := join (a:=96) (n:=32) (m:=58) (z:=42030) (w:=23719) p16007x3_4 p16007x4_6
private theorem p16007x0_6 : Sum (page 16007) 0 186 17687 := join (a:=0) (n:=96) (m:=90) (z:=(-48062)) (w:=65749) p16007x0_3 p16007x3_6
private theorem r16007 : Mixed 16007 16008 := rect_one (certify (K:=328) (blocks:=186) (s:=(-1614)) (t:=17687) (by decide +kernel) s16007x0_2 p16007x0_6 (by decide +kernel))
private theorem g16007 : Mixed 16008 16033 := from_sparse (skip_interval (n:=25) (w:=0x20088081204058083208018084a042980806100280886040d8080e08) (by decide +kernel))
private theorem s16033x0_1 : Sum (candidate 16033) 1 192 (-2789) := checked (by decide +kernel)
private theorem s16033x1_2 : Sum (candidate 16033) 193 135 1230 := checked (by decide +kernel)
private theorem s16033x0_2 : Sum (candidate 16033) 1 327 (-1559) := join (a:=1) (n:=192) (m:=135) (z:=(-2789)) (w:=1230) s16033x0_1 s16033x1_2
private theorem p16033x0_1 : Sum (page 16033) 0 32 57406 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16033x1_2 : Sum (page 16033) 32 32 (-46307) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16033x2_3 : Sum (page 16033) 64 32 (-59059) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16033x1_3 : Sum (page 16033) 32 64 (-105366) := join (a:=32) (n:=32) (m:=32) (z:=(-46307)) (w:=(-59059)) p16033x1_2 p16033x2_3
private theorem p16033x0_3 : Sum (page 16033) 0 96 (-47960) := join (a:=0) (n:=32) (m:=64) (z:=57406) (w:=(-105366)) p16033x0_1 p16033x1_3
private theorem p16033x3_4 : Sum (page 16033) 96 32 41991 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16033x4_5 : Sum (page 16033) 128 32 6162 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16033x5_6 : Sum (page 16033) 160 26 17390 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16033x4_6 : Sum (page 16033) 128 58 23552 := join (a:=128) (n:=32) (m:=26) (z:=6162) (w:=17390) p16033x4_5 p16033x5_6
private theorem p16033x3_6 : Sum (page 16033) 96 90 65543 := join (a:=96) (n:=32) (m:=58) (z:=41991) (w:=23552) p16033x3_4 p16033x4_6
private theorem p16033x0_6 : Sum (page 16033) 0 186 17583 := join (a:=0) (n:=96) (m:=90) (z:=(-47960)) (w:=65543) p16033x0_3 p16033x3_6
private theorem r16033 : Mixed 16033 16034 := rect_one (certify (K:=327) (blocks:=186) (s:=(-1559)) (t:=17583) (by decide +kernel) s16033x0_2 p16033x0_6 (by decide +kernel))
private theorem g16033 : Mixed 16034 16057 := from_sparse (skip_interval (n:=23) (w:=0x200a02018100e02058401202028107a02018205602038100602) (by decide +kernel))
private theorem s16057x0_1 : Sum (candidate 16057) 1 192 (-2723) := checked (by decide +kernel)
private theorem s16057x1_2 : Sum (candidate 16057) 193 136 1213 := checked (by decide +kernel)
private theorem s16057x0_2 : Sum (candidate 16057) 1 328 (-1510) := join (a:=1) (n:=192) (m:=136) (z:=(-2723)) (w:=1213) s16057x0_1 s16057x1_2
private theorem p16057x0_1 : Sum (page 16057) 0 32 57361 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16057x1_2 : Sum (page 16057) 32 32 (-46279) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16057x2_3 : Sum (page 16057) 64 32 (-59005) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16057x1_3 : Sum (page 16057) 32 64 (-105284) := join (a:=32) (n:=32) (m:=32) (z:=(-46279)) (w:=(-59005)) p16057x1_2 p16057x2_3
private theorem p16057x0_3 : Sum (page 16057) 0 96 (-47923) := join (a:=0) (n:=32) (m:=64) (z:=57361) (w:=(-105284)) p16057x0_1 p16057x1_3
private theorem p16057x3_4 : Sum (page 16057) 96 32 41931 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16057x4_5 : Sum (page 16057) 128 32 6189 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16057x5_6 : Sum (page 16057) 160 25 17058 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16057x4_6 : Sum (page 16057) 128 57 23247 := join (a:=128) (n:=32) (m:=25) (z:=6189) (w:=17058) p16057x4_5 p16057x5_6
private theorem p16057x3_6 : Sum (page 16057) 96 89 65178 := join (a:=96) (n:=32) (m:=57) (z:=41931) (w:=23247) p16057x3_4 p16057x4_6
private theorem p16057x0_6 : Sum (page 16057) 0 185 17255 := join (a:=0) (n:=96) (m:=89) (z:=(-47923)) (w:=65178) p16057x0_3 p16057x3_6
private theorem r16057 : Mixed 16057 16058 := rect_one (certify (K:=328) (blocks:=185) (s:=(-1510)) (t:=17255) (by decide +kernel) s16057x0_2 p16057x0_6 (by decide +kernel))
private theorem g16057 : Mixed 16058 16061 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s16061x0_1 : Sum (candidate 16061) 1 192 (-2778) := checked (by decide +kernel)
private theorem s16061x1_2 : Sum (candidate 16061) 193 136 1212 := checked (by decide +kernel)
private theorem s16061x0_2 : Sum (candidate 16061) 1 328 (-1566) := join (a:=1) (n:=192) (m:=136) (z:=(-2778)) (w:=1212) s16061x0_1 s16061x1_2
private theorem p16061x0_1 : Sum (page 16061) 0 32 57329 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16061x1_2 : Sum (page 16061) 32 32 (-46163) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16061x2_3 : Sum (page 16061) 64 32 (-59019) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16061x1_3 : Sum (page 16061) 32 64 (-105182) := join (a:=32) (n:=32) (m:=32) (z:=(-46163)) (w:=(-59019)) p16061x1_2 p16061x2_3
private theorem p16061x0_3 : Sum (page 16061) 0 96 (-47853) := join (a:=0) (n:=32) (m:=64) (z:=57329) (w:=(-105182)) p16061x0_1 p16061x1_3
private theorem p16061x3_4 : Sum (page 16061) 96 32 41882 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16061x4_5 : Sum (page 16061) 128 32 6211 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16061x5_6 : Sum (page 16061) 160 25 17071 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16061x4_6 : Sum (page 16061) 128 57 23282 := join (a:=128) (n:=32) (m:=25) (z:=6211) (w:=17071) p16061x4_5 p16061x5_6
private theorem p16061x3_6 : Sum (page 16061) 96 89 65164 := join (a:=96) (n:=32) (m:=57) (z:=41882) (w:=23282) p16061x3_4 p16061x4_6
private theorem p16061x0_6 : Sum (page 16061) 0 185 17311 := join (a:=0) (n:=96) (m:=89) (z:=(-47853)) (w:=65164) p16061x0_3 p16061x3_6
private theorem r16061 : Mixed 16061 16062 := rect_one (certify (K:=328) (blocks:=185) (s:=(-1566)) (t:=17311) (by decide +kernel) s16061x0_2 p16061x0_6 (by decide +kernel))
private theorem g16061 : Mixed 16062 16063 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s16063x0_1 : Sum (candidate 16063) 1 192 (-2827) := checked (by decide +kernel)
private theorem s16063x1_2 : Sum (candidate 16063) 193 136 1276 := checked (by decide +kernel)
private theorem s16063x0_2 : Sum (candidate 16063) 1 328 (-1551) := join (a:=1) (n:=192) (m:=136) (z:=(-2827)) (w:=1276) s16063x0_1 s16063x1_2
private theorem p16063x0_1 : Sum (page 16063) 0 32 57302 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16063x1_2 : Sum (page 16063) 32 32 (-46106) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16063x2_3 : Sum (page 16063) 64 32 (-59059) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16063x1_3 : Sum (page 16063) 32 64 (-105165) := join (a:=32) (n:=32) (m:=32) (z:=(-46106)) (w:=(-59059)) p16063x1_2 p16063x2_3
private theorem p16063x0_3 : Sum (page 16063) 0 96 (-47863) := join (a:=0) (n:=32) (m:=64) (z:=57302) (w:=(-105165)) p16063x0_1 p16063x1_3
private theorem p16063x3_4 : Sum (page 16063) 96 32 41886 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16063x4_5 : Sum (page 16063) 128 32 6215 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16063x5_6 : Sum (page 16063) 160 25 17058 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16063x4_6 : Sum (page 16063) 128 57 23273 := join (a:=128) (n:=32) (m:=25) (z:=6215) (w:=17058) p16063x4_5 p16063x5_6
private theorem p16063x3_6 : Sum (page 16063) 96 89 65159 := join (a:=96) (n:=32) (m:=57) (z:=41886) (w:=23273) p16063x3_4 p16063x4_6
private theorem p16063x0_6 : Sum (page 16063) 0 185 17296 := join (a:=0) (n:=96) (m:=89) (z:=(-47863)) (w:=65159) p16063x0_3 p16063x3_6
private theorem r16063 : Mixed 16063 16064 := rect_one (certify (K:=328) (blocks:=185) (s:=(-1551)) (t:=17296) (by decide +kernel) s16063x0_2 p16063x0_6 (by decide +kernel))
private theorem g16063 : Mixed 16064 16067 := from_sparse (skip_interval (n:=3) (w:=0x83640) (by decide +kernel))
private theorem s16067x0_1 : Sum (candidate 16067) 1 192 (-2718) := checked (by decide +kernel)
private theorem s16067x1_2 : Sum (candidate 16067) 193 136 1307 := checked (by decide +kernel)
private theorem s16067x0_2 : Sum (candidate 16067) 1 328 (-1411) := join (a:=1) (n:=192) (m:=136) (z:=(-2718)) (w:=1307) s16067x0_1 s16067x1_2
private theorem p16067x0_1 : Sum (page 16067) 0 32 57355 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16067x1_2 : Sum (page 16067) 32 32 (-46309) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16067x2_3 : Sum (page 16067) 64 32 (-58955) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16067x1_3 : Sum (page 16067) 32 64 (-105264) := join (a:=32) (n:=32) (m:=32) (z:=(-46309)) (w:=(-58955)) p16067x1_2 p16067x2_3
private theorem p16067x0_3 : Sum (page 16067) 0 96 (-47909) := join (a:=0) (n:=32) (m:=64) (z:=57355) (w:=(-105264)) p16067x0_1 p16067x1_3
private theorem p16067x3_4 : Sum (page 16067) 96 32 41830 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16067x4_5 : Sum (page 16067) 128 32 6204 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16067x5_6 : Sum (page 16067) 160 25 17031 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16067x4_6 : Sum (page 16067) 128 57 23235 := join (a:=128) (n:=32) (m:=25) (z:=6204) (w:=17031) p16067x4_5 p16067x5_6
private theorem p16067x3_6 : Sum (page 16067) 96 89 65065 := join (a:=96) (n:=32) (m:=57) (z:=41830) (w:=23235) p16067x3_4 p16067x4_6
private theorem p16067x0_6 : Sum (page 16067) 0 185 17156 := join (a:=0) (n:=96) (m:=89) (z:=(-47909)) (w:=65065) p16067x0_3 p16067x3_6
private theorem r16067 : Mixed 16067 16068 := rect_one (certify (K:=328) (blocks:=185) (s:=(-1411)) (t:=17156) (by decide +kernel) s16067x0_2 p16067x0_6 (by decide +kernel))
private theorem g16067 : Mixed 16068 16069 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s16069x0_1 : Sum (candidate 16069) 1 192 (-2759) := checked (by decide +kernel)
private theorem s16069x1_2 : Sum (candidate 16069) 193 136 1279 := checked (by decide +kernel)
private theorem s16069x0_2 : Sum (candidate 16069) 1 328 (-1480) := join (a:=1) (n:=192) (m:=136) (z:=(-2759)) (w:=1279) s16069x0_1 s16069x1_2
private theorem p16069x0_1 : Sum (page 16069) 0 32 57334 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16069x1_2 : Sum (page 16069) 32 32 (-46182) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16069x2_3 : Sum (page 16069) 64 32 (-59024) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16069x1_3 : Sum (page 16069) 32 64 (-105206) := join (a:=32) (n:=32) (m:=32) (z:=(-46182)) (w:=(-59024)) p16069x1_2 p16069x2_3
private theorem p16069x0_3 : Sum (page 16069) 0 96 (-47872) := join (a:=0) (n:=32) (m:=64) (z:=57334) (w:=(-105206)) p16069x0_1 p16069x1_3
private theorem p16069x3_4 : Sum (page 16069) 96 32 41837 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16069x4_5 : Sum (page 16069) 128 32 6200 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16069x5_6 : Sum (page 16069) 160 25 17060 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16069x4_6 : Sum (page 16069) 128 57 23260 := join (a:=128) (n:=32) (m:=25) (z:=6200) (w:=17060) p16069x4_5 p16069x5_6
private theorem p16069x3_6 : Sum (page 16069) 96 89 65097 := join (a:=96) (n:=32) (m:=57) (z:=41837) (w:=23260) p16069x3_4 p16069x4_6
private theorem p16069x0_6 : Sum (page 16069) 0 185 17225 := join (a:=0) (n:=96) (m:=89) (z:=(-47872)) (w:=65097) p16069x0_3 p16069x3_6
private theorem r16069 : Mixed 16069 16070 := rect_one (certify (K:=328) (blocks:=185) (s:=(-1480)) (t:=17225) (by decide +kernel) s16069x0_2 p16069x0_6 (by decide +kernel))
private theorem g16069 : Mixed 16070 16073 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s16073x0_1 : Sum (candidate 16073) 1 192 (-2730) := checked (by decide +kernel)
private theorem s16073x1_2 : Sum (candidate 16073) 193 136 1250 := checked (by decide +kernel)
private theorem s16073x0_2 : Sum (candidate 16073) 1 328 (-1480) := join (a:=1) (n:=192) (m:=136) (z:=(-2730)) (w:=1250) s16073x0_1 s16073x1_2
private theorem p16073x0_1 : Sum (page 16073) 0 32 57298 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16073x1_2 : Sum (page 16073) 32 32 (-46191) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16073x2_3 : Sum (page 16073) 64 32 (-58932) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16073x1_3 : Sum (page 16073) 32 64 (-105123) := join (a:=32) (n:=32) (m:=32) (z:=(-46191)) (w:=(-58932)) p16073x1_2 p16073x2_3
private theorem p16073x0_3 : Sum (page 16073) 0 96 (-47825) := join (a:=0) (n:=32) (m:=64) (z:=57298) (w:=(-105123)) p16073x0_1 p16073x1_3
private theorem p16073x3_4 : Sum (page 16073) 96 32 41849 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16073x4_5 : Sum (page 16073) 128 32 6153 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16073x5_6 : Sum (page 16073) 160 25 17048 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16073x4_6 : Sum (page 16073) 128 57 23201 := join (a:=128) (n:=32) (m:=25) (z:=6153) (w:=17048) p16073x4_5 p16073x5_6
private theorem p16073x3_6 : Sum (page 16073) 96 89 65050 := join (a:=96) (n:=32) (m:=57) (z:=41849) (w:=23201) p16073x3_4 p16073x4_6
private theorem p16073x0_6 : Sum (page 16073) 0 185 17225 := join (a:=0) (n:=96) (m:=89) (z:=(-47825)) (w:=65050) p16073x0_3 p16073x3_6
private theorem r16073 : Mixed 16073 16074 := rect_one (certify (K:=328) (blocks:=185) (s:=(-1480)) (t:=17225) (by decide +kernel) s16073x0_2 p16073x0_6 (by decide +kernel))
private theorem g16073 : Mixed 16074 16087 := from_sparse (skip_interval (n:=13) (w:=0x2028101202068400e02018103202) (by decide +kernel))
private theorem s16087x0_1 : Sum (candidate 16087) 1 192 (-2763) := checked (by decide +kernel)
private theorem s16087x1_2 : Sum (candidate 16087) 193 136 1366 := checked (by decide +kernel)
private theorem s16087x0_2 : Sum (candidate 16087) 1 328 (-1397) := join (a:=1) (n:=192) (m:=136) (z:=(-2763)) (w:=1366) s16087x0_1 s16087x1_2
private theorem p16087x0_1 : Sum (page 16087) 0 32 57195 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16087x1_2 : Sum (page 16087) 32 32 (-46089) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16087x2_3 : Sum (page 16087) 64 32 (-58976) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16087x1_3 : Sum (page 16087) 32 64 (-105065) := join (a:=32) (n:=32) (m:=32) (z:=(-46089)) (w:=(-58976)) p16087x1_2 p16087x2_3
private theorem p16087x0_3 : Sum (page 16087) 0 96 (-47870) := join (a:=0) (n:=32) (m:=64) (z:=57195) (w:=(-105065)) p16087x0_1 p16087x1_3
private theorem p16087x3_4 : Sum (page 16087) 96 32 41796 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16087x4_5 : Sum (page 16087) 128 32 6246 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16087x5_6 : Sum (page 16087) 160 25 16970 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16087x4_6 : Sum (page 16087) 128 57 23216 := join (a:=128) (n:=32) (m:=25) (z:=6246) (w:=16970) p16087x4_5 p16087x5_6
private theorem p16087x3_6 : Sum (page 16087) 96 89 65012 := join (a:=96) (n:=32) (m:=57) (z:=41796) (w:=23216) p16087x3_4 p16087x4_6
private theorem p16087x0_6 : Sum (page 16087) 0 185 17142 := join (a:=0) (n:=96) (m:=89) (z:=(-47870)) (w:=65012) p16087x0_3 p16087x3_6
private theorem r16087 : Mixed 16087 16088 := rect_one (certify (K:=328) (blocks:=185) (s:=(-1397)) (t:=17142) (by decide +kernel) s16087x0_2 p16087x0_6 (by decide +kernel))
private theorem g16087 : Mixed 16088 16091 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s16091x0_1 : Sum (candidate 16091) 1 192 (-2865) := checked (by decide +kernel)
private theorem s16091x1_2 : Sum (candidate 16091) 193 136 1374 := checked (by decide +kernel)
private theorem s16091x0_2 : Sum (candidate 16091) 1 328 (-1491) := join (a:=1) (n:=192) (m:=136) (z:=(-2865)) (w:=1374) s16091x0_1 s16091x1_2
private theorem p16091x0_1 : Sum (page 16091) 0 32 57226 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16091x1_2 : Sum (page 16091) 32 32 (-46141) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16091x2_3 : Sum (page 16091) 64 32 (-58869) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16091x1_3 : Sum (page 16091) 32 64 (-105010) := join (a:=32) (n:=32) (m:=32) (z:=(-46141)) (w:=(-58869)) p16091x1_2 p16091x2_3
private theorem p16091x0_3 : Sum (page 16091) 0 96 (-47784) := join (a:=0) (n:=32) (m:=64) (z:=57226) (w:=(-105010)) p16091x0_1 p16091x1_3
private theorem p16091x3_4 : Sum (page 16091) 96 32 41787 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16091x4_5 : Sum (page 16091) 128 32 6240 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16091x5_6 : Sum (page 16091) 160 25 16993 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16091x4_6 : Sum (page 16091) 128 57 23233 := join (a:=128) (n:=32) (m:=25) (z:=6240) (w:=16993) p16091x4_5 p16091x5_6
private theorem p16091x3_6 : Sum (page 16091) 96 89 65020 := join (a:=96) (n:=32) (m:=57) (z:=41787) (w:=23233) p16091x3_4 p16091x4_6
private theorem p16091x0_6 : Sum (page 16091) 0 185 17236 := join (a:=0) (n:=96) (m:=89) (z:=(-47784)) (w:=65020) p16091x0_3 p16091x3_6
private theorem r16091 : Mixed 16091 16092 := rect_one (certify (K:=328) (blocks:=185) (s:=(-1491)) (t:=17236) (by decide +kernel) s16091x0_2 p16091x0_6 (by decide +kernel))
private theorem g16091 : Mixed 16092 16097 := from_sparse (skip_interval (n:=5) (w:=0x20018080e04) (by decide +kernel))
private theorem s16097x0_1 : Sum (candidate 16097) 1 192 (-2834) := checked (by decide +kernel)
private theorem s16097x1_2 : Sum (candidate 16097) 193 135 1284 := checked (by decide +kernel)
private theorem s16097x0_2 : Sum (candidate 16097) 1 327 (-1550) := join (a:=1) (n:=192) (m:=135) (z:=(-2834)) (w:=1284) s16097x0_1 s16097x1_2
private theorem p16097x0_1 : Sum (page 16097) 0 32 57233 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16097x1_2 : Sum (page 16097) 32 32 (-46106) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16097x2_3 : Sum (page 16097) 64 32 (-58797) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16097x1_3 : Sum (page 16097) 32 64 (-104903) := join (a:=32) (n:=32) (m:=32) (z:=(-46106)) (w:=(-58797)) p16097x1_2 p16097x2_3
private theorem p16097x0_3 : Sum (page 16097) 0 96 (-47670) := join (a:=0) (n:=32) (m:=64) (z:=57233) (w:=(-104903)) p16097x0_1 p16097x1_3
private theorem p16097x3_4 : Sum (page 16097) 96 32 41732 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16097x4_5 : Sum (page 16097) 128 32 6186 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16097x5_6 : Sum (page 16097) 160 25 16999 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16097x4_6 : Sum (page 16097) 128 57 23185 := join (a:=128) (n:=32) (m:=25) (z:=6186) (w:=16999) p16097x4_5 p16097x5_6
private theorem p16097x3_6 : Sum (page 16097) 96 89 64917 := join (a:=96) (n:=32) (m:=57) (z:=41732) (w:=23185) p16097x3_4 p16097x4_6
private theorem p16097x0_6 : Sum (page 16097) 0 185 17247 := join (a:=0) (n:=96) (m:=89) (z:=(-47670)) (w:=64917) p16097x0_3 p16097x3_6
private theorem r16097 : Mixed 16097 16098 := rect_one (certify (K:=327) (blocks:=185) (s:=(-1550)) (t:=17247) (by decide +kernel) s16097x0_2 p16097x0_6 (by decide +kernel))
private theorem g16097 : Mixed 16098 16103 := from_sparse (skip_interval (n:=5) (w:=0x2048102202) (by decide +kernel))
private theorem s16103x0_1 : Sum (candidate 16103) 1 192 (-2705) := checked (by decide +kernel)
private theorem s16103x1_2 : Sum (candidate 16103) 193 135 1178 := checked (by decide +kernel)
private theorem s16103x0_2 : Sum (candidate 16103) 1 327 (-1527) := join (a:=1) (n:=192) (m:=135) (z:=(-2705)) (w:=1178) s16103x0_1 s16103x1_2
private theorem p16103x0_1 : Sum (page 16103) 0 32 57189 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16103x1_2 : Sum (page 16103) 32 32 (-46088) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16103x2_3 : Sum (page 16103) 64 32 (-58835) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16103x1_3 : Sum (page 16103) 32 64 (-104923) := join (a:=32) (n:=32) (m:=32) (z:=(-46088)) (w:=(-58835)) p16103x1_2 p16103x2_3
private theorem p16103x0_3 : Sum (page 16103) 0 96 (-47734) := join (a:=0) (n:=32) (m:=64) (z:=57189) (w:=(-104923)) p16103x0_1 p16103x1_3
private theorem p16103x3_4 : Sum (page 16103) 96 32 41774 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16103x4_5 : Sum (page 16103) 128 32 6185 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16103x5_6 : Sum (page 16103) 160 25 16999 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16103x4_6 : Sum (page 16103) 128 57 23184 := join (a:=128) (n:=32) (m:=25) (z:=6185) (w:=16999) p16103x4_5 p16103x5_6
private theorem p16103x3_6 : Sum (page 16103) 96 89 64958 := join (a:=96) (n:=32) (m:=57) (z:=41774) (w:=23184) p16103x3_4 p16103x4_6
private theorem p16103x0_6 : Sum (page 16103) 0 185 17224 := join (a:=0) (n:=96) (m:=89) (z:=(-47734)) (w:=64958) p16103x0_3 p16103x3_6
private theorem r16103 : Mixed 16103 16104 := rect_one (certify (K:=327) (blocks:=185) (s:=(-1527)) (t:=17224) (by decide +kernel) s16103x0_2 p16103x0_6 (by decide +kernel))
private theorem g16103 : Mixed 16104 16111 := from_sparse (skip_interval (n:=7) (w:=0x8b204018080a08) (by decide +kernel))
private theorem s16111x0_1 : Sum (candidate 16111) 1 192 (-2749) := checked (by decide +kernel)
private theorem s16111x1_2 : Sum (candidate 16111) 193 135 1255 := checked (by decide +kernel)
private theorem s16111x0_2 : Sum (candidate 16111) 1 327 (-1494) := join (a:=1) (n:=192) (m:=135) (z:=(-2749)) (w:=1255) s16111x0_1 s16111x1_2
private theorem p16111x0_1 : Sum (page 16111) 0 32 57184 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16111x1_2 : Sum (page 16111) 32 32 (-46033) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16111x2_3 : Sum (page 16111) 64 32 (-58870) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16111x1_3 : Sum (page 16111) 32 64 (-104903) := join (a:=32) (n:=32) (m:=32) (z:=(-46033)) (w:=(-58870)) p16111x1_2 p16111x2_3
private theorem p16111x0_3 : Sum (page 16111) 0 96 (-47719) := join (a:=0) (n:=32) (m:=64) (z:=57184) (w:=(-104903)) p16111x0_1 p16111x1_3
private theorem p16111x3_4 : Sum (page 16111) 96 32 41757 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16111x4_5 : Sum (page 16111) 128 32 6144 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16111x5_6 : Sum (page 16111) 160 25 17009 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16111x4_6 : Sum (page 16111) 128 57 23153 := join (a:=128) (n:=32) (m:=25) (z:=6144) (w:=17009) p16111x4_5 p16111x5_6
private theorem p16111x3_6 : Sum (page 16111) 96 89 64910 := join (a:=96) (n:=32) (m:=57) (z:=41757) (w:=23153) p16111x3_4 p16111x4_6
private theorem p16111x0_6 : Sum (page 16111) 0 185 17191 := join (a:=0) (n:=96) (m:=89) (z:=(-47719)) (w:=64910) p16111x0_3 p16111x3_6
private theorem r16111 : Mixed 16111 16112 := rect_one (certify (K:=327) (blocks:=185) (s:=(-1494)) (t:=17191) (by decide +kernel) s16111x0_2 p16111x0_6 (by decide +kernel))
private theorem g16111 : Mixed 16112 16127 := from_sparse (skip_interval (n:=15) (w:=0x806040b8085e08288088e04028080610) (by decide +kernel))
private theorem s16127x0_1 : Sum (candidate 16127) 1 192 (-2747) := checked (by decide +kernel)
private theorem s16127x1_2 : Sum (candidate 16127) 193 135 1278 := checked (by decide +kernel)
private theorem s16127x0_2 : Sum (candidate 16127) 1 327 (-1469) := join (a:=1) (n:=192) (m:=135) (z:=(-2747)) (w:=1278) s16127x0_1 s16127x1_2
private theorem p16127x0_1 : Sum (page 16127) 0 32 57114 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16127x1_2 : Sum (page 16127) 32 32 (-46028) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16127x2_3 : Sum (page 16127) 64 32 (-58818) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16127x1_3 : Sum (page 16127) 32 64 (-104846) := join (a:=32) (n:=32) (m:=32) (z:=(-46028)) (w:=(-58818)) p16127x1_2 p16127x2_3
private theorem p16127x0_3 : Sum (page 16127) 0 96 (-47732) := join (a:=0) (n:=32) (m:=64) (z:=57114) (w:=(-104846)) p16127x0_1 p16127x1_3
private theorem p16127x3_4 : Sum (page 16127) 96 32 41703 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16127x4_5 : Sum (page 16127) 128 32 6234 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16127x5_6 : Sum (page 16127) 160 25 16961 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16127x4_6 : Sum (page 16127) 128 57 23195 := join (a:=128) (n:=32) (m:=25) (z:=6234) (w:=16961) p16127x4_5 p16127x5_6
private theorem p16127x3_6 : Sum (page 16127) 96 89 64898 := join (a:=96) (n:=32) (m:=57) (z:=41703) (w:=23195) p16127x3_4 p16127x4_6
private theorem p16127x0_6 : Sum (page 16127) 0 185 17166 := join (a:=0) (n:=96) (m:=89) (z:=(-47732)) (w:=64898) p16127x0_3 p16127x3_6
private theorem r16127 : Mixed 16127 16128 := rect_one (certify (K:=327) (blocks:=185) (s:=(-1469)) (t:=17166) (by decide +kernel) s16127x0_2 p16127x0_6 (by decide +kernel))
private theorem g16127 : Mixed 16128 16129 := from_sparse (skip_interval (n:=1) (w:=0x3f) (by decide +kernel))
private theorem s16129x0_1 : Sum (candidate 16129) 1 192 (-2753) := checked (by decide +kernel)
private theorem s16129x1_2 : Sum (candidate 16129) 193 135 1290 := checked (by decide +kernel)
private theorem s16129x0_2 : Sum (candidate 16129) 1 327 (-1463) := join (a:=1) (n:=192) (m:=135) (z:=(-2753)) (w:=1290) s16129x0_1 s16129x1_2
private theorem p16129x0_1 : Sum (page 16129) 0 32 57069 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16129x1_2 : Sum (page 16129) 32 32 (-45919) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16129x2_3 : Sum (page 16129) 64 32 (-58863) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16129x1_3 : Sum (page 16129) 32 64 (-104782) := join (a:=32) (n:=32) (m:=32) (z:=(-45919)) (w:=(-58863)) p16129x1_2 p16129x2_3
private theorem p16129x0_3 : Sum (page 16129) 0 96 (-47713) := join (a:=0) (n:=32) (m:=64) (z:=57069) (w:=(-104782)) p16129x0_1 p16129x1_3
private theorem p16129x3_4 : Sum (page 16129) 96 32 41677 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16129x4_5 : Sum (page 16129) 128 32 6217 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16129x5_6 : Sum (page 16129) 160 25 16979 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16129x4_6 : Sum (page 16129) 128 57 23196 := join (a:=128) (n:=32) (m:=25) (z:=6217) (w:=16979) p16129x4_5 p16129x5_6
private theorem p16129x3_6 : Sum (page 16129) 96 89 64873 := join (a:=96) (n:=32) (m:=57) (z:=41677) (w:=23196) p16129x3_4 p16129x4_6
private theorem p16129x0_6 : Sum (page 16129) 0 185 17160 := join (a:=0) (n:=96) (m:=89) (z:=(-47713)) (w:=64873) p16129x0_3 p16129x3_6
private theorem r16129 : Mixed 16129 16130 := rect_one (certify (K:=327) (blocks:=185) (s:=(-1463)) (t:=17160) (by decide +kernel) s16129x0_2 p16129x0_6 (by decide +kernel))
private theorem g16129 : Mixed 16130 16139 := from_sparse (skip_interval (n:=9) (w:=0x2048200a02068100602) (by decide +kernel))
private theorem s16139x0_1 : Sum (candidate 16139) 1 192 (-2825) := checked (by decide +kernel)
private theorem s16139x1_2 : Sum (candidate 16139) 193 135 1249 := checked (by decide +kernel)
private theorem s16139x0_2 : Sum (candidate 16139) 1 327 (-1576) := join (a:=1) (n:=192) (m:=135) (z:=(-2825)) (w:=1249) s16139x0_1 s16139x1_2
private theorem p16139x0_1 : Sum (page 16139) 0 32 57056 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16139x1_2 : Sum (page 16139) 32 32 (-45980) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16139x2_3 : Sum (page 16139) 64 32 (-58671) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16139x1_3 : Sum (page 16139) 32 64 (-104651) := join (a:=32) (n:=32) (m:=32) (z:=(-45980)) (w:=(-58671)) p16139x1_2 p16139x2_3
private theorem p16139x0_3 : Sum (page 16139) 0 96 (-47595) := join (a:=0) (n:=32) (m:=64) (z:=57056) (w:=(-104651)) p16139x0_1 p16139x1_3
private theorem p16139x3_4 : Sum (page 16139) 96 32 41694 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16139x4_5 : Sum (page 16139) 128 32 6225 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16139x5_6 : Sum (page 16139) 160 25 16949 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16139x4_6 : Sum (page 16139) 128 57 23174 := join (a:=128) (n:=32) (m:=25) (z:=6225) (w:=16949) p16139x4_5 p16139x5_6
private theorem p16139x3_6 : Sum (page 16139) 96 89 64868 := join (a:=96) (n:=32) (m:=57) (z:=41694) (w:=23174) p16139x3_4 p16139x4_6
private theorem p16139x0_6 : Sum (page 16139) 0 185 17273 := join (a:=0) (n:=96) (m:=89) (z:=(-47595)) (w:=64868) p16139x0_3 p16139x3_6
private theorem r16139 : Mixed 16139 16140 := rect_one (certify (K:=327) (blocks:=185) (s:=(-1576)) (t:=17273) (by decide +kernel) s16139x0_2 p16139x0_6 (by decide +kernel))
private theorem g16139 : Mixed 16140 16141 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s16141x0_1 : Sum (candidate 16141) 1 192 (-2843) := checked (by decide +kernel)
private theorem s16141x1_2 : Sum (candidate 16141) 193 135 1304 := checked (by decide +kernel)
private theorem s16141x0_2 : Sum (candidate 16141) 1 327 (-1539) := join (a:=1) (n:=192) (m:=135) (z:=(-2843)) (w:=1304) s16141x0_1 s16141x1_2
private theorem p16141x0_1 : Sum (page 16141) 0 32 57070 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16141x1_2 : Sum (page 16141) 32 32 (-45951) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16141x2_3 : Sum (page 16141) 64 32 (-58627) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16141x1_3 : Sum (page 16141) 32 64 (-104578) := join (a:=32) (n:=32) (m:=32) (z:=(-45951)) (w:=(-58627)) p16141x1_2 p16141x2_3
private theorem p16141x0_3 : Sum (page 16141) 0 96 (-47508) := join (a:=0) (n:=32) (m:=64) (z:=57070) (w:=(-104578)) p16141x0_1 p16141x1_3
private theorem p16141x3_4 : Sum (page 16141) 96 32 41659 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16141x4_5 : Sum (page 16141) 128 32 6156 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16141x5_6 : Sum (page 16141) 160 25 16929 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16141x4_6 : Sum (page 16141) 128 57 23085 := join (a:=128) (n:=32) (m:=25) (z:=6156) (w:=16929) p16141x4_5 p16141x5_6
private theorem p16141x3_6 : Sum (page 16141) 96 89 64744 := join (a:=96) (n:=32) (m:=57) (z:=41659) (w:=23085) p16141x3_4 p16141x4_6
private theorem p16141x0_6 : Sum (page 16141) 0 185 17236 := join (a:=0) (n:=96) (m:=89) (z:=(-47508)) (w:=64744) p16141x0_3 p16141x3_6
private theorem r16141 : Mixed 16141 16142 := rect_one (certify (K:=327) (blocks:=185) (s:=(-1539)) (t:=17236) (by decide +kernel) s16141x0_2 p16141x0_6 (by decide +kernel))
private theorem g16141 : Mixed 16142 16183 := from_sparse (skip_interval (n:=41) (w:=0x20581006020384032020d810ce02098200602028100e020188016023581012020e8203e02018108602028400602) (by decide +kernel))
private theorem s16183x0_1 : Sum (candidate 16183) 1 192 (-2701) := checked (by decide +kernel)
private theorem s16183x1_2 : Sum (candidate 16183) 193 134 1324 := checked (by decide +kernel)
private theorem s16183x0_2 : Sum (candidate 16183) 1 326 (-1377) := join (a:=1) (n:=192) (m:=134) (z:=(-2701)) (w:=1324) s16183x0_1 s16183x1_2
private theorem p16183x0_1 : Sum (page 16183) 0 32 56920 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16183x1_2 : Sum (page 16183) 32 32 (-45834) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16183x2_3 : Sum (page 16183) 64 32 (-58568) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16183x1_3 : Sum (page 16183) 32 64 (-104402) := join (a:=32) (n:=32) (m:=32) (z:=(-45834)) (w:=(-58568)) p16183x1_2 p16183x2_3
private theorem p16183x0_3 : Sum (page 16183) 0 96 (-47482) := join (a:=0) (n:=32) (m:=64) (z:=56920) (w:=(-104402)) p16183x0_1 p16183x1_3
private theorem p16183x3_4 : Sum (page 16183) 96 32 41510 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16183x4_5 : Sum (page 16183) 128 32 6091 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16183x5_6 : Sum (page 16183) 160 25 16907 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16183x4_6 : Sum (page 16183) 128 57 22998 := join (a:=128) (n:=32) (m:=25) (z:=6091) (w:=16907) p16183x4_5 p16183x5_6
private theorem p16183x3_6 : Sum (page 16183) 96 89 64508 := join (a:=96) (n:=32) (m:=57) (z:=41510) (w:=22998) p16183x3_4 p16183x4_6
private theorem p16183x0_6 : Sum (page 16183) 0 185 17026 := join (a:=0) (n:=96) (m:=89) (z:=(-47482)) (w:=64508) p16183x0_3 p16183x3_6
private theorem r16183 : Mixed 16183 16184 := rect_one (certify (K:=326) (blocks:=185) (s:=(-1377)) (t:=17026) (by decide +kernel) s16183x0_2 p16183x0_6 (by decide +kernel))
private theorem g16183 : Mixed 16184 16187 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s16187x0_1 : Sum (candidate 16187) 1 192 (-2698) := checked (by decide +kernel)
private theorem s16187x1_2 : Sum (candidate 16187) 193 134 1231 := checked (by decide +kernel)
private theorem s16187x0_2 : Sum (candidate 16187) 1 326 (-1467) := join (a:=1) (n:=192) (m:=134) (z:=(-2698)) (w:=1231) s16187x0_1 s16187x1_2
private theorem p16187x0_1 : Sum (page 16187) 0 32 56883 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16187x1_2 : Sum (page 16187) 32 32 (-45856) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16187x2_3 : Sum (page 16187) 64 32 (-58482) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16187x1_3 : Sum (page 16187) 32 64 (-104338) := join (a:=32) (n:=32) (m:=32) (z:=(-45856)) (w:=(-58482)) p16187x1_2 p16187x2_3
private theorem p16187x0_3 : Sum (page 16187) 0 96 (-47455) := join (a:=0) (n:=32) (m:=64) (z:=56883) (w:=(-104338)) p16187x0_1 p16187x1_3
private theorem p16187x3_4 : Sum (page 16187) 96 32 41560 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16187x4_5 : Sum (page 16187) 128 32 6122 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16187x5_6 : Sum (page 16187) 160 25 16889 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16187x4_6 : Sum (page 16187) 128 57 23011 := join (a:=128) (n:=32) (m:=25) (z:=6122) (w:=16889) p16187x4_5 p16187x5_6
private theorem p16187x3_6 : Sum (page 16187) 96 89 64571 := join (a:=96) (n:=32) (m:=57) (z:=41560) (w:=23011) p16187x3_4 p16187x4_6
private theorem p16187x0_6 : Sum (page 16187) 0 185 17116 := join (a:=0) (n:=96) (m:=89) (z:=(-47455)) (w:=64571) p16187x0_3 p16187x3_6
private theorem r16187 : Mixed 16187 16188 := rect_one (certify (K:=326) (blocks:=185) (s:=(-1467)) (t:=17116) (by decide +kernel) s16187x0_2 p16187x0_6 (by decide +kernel))
private theorem g16187 : Mixed 16188 16189 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s16189x0_1 : Sum (candidate 16189) 1 192 (-2750) := checked (by decide +kernel)
private theorem s16189x1_2 : Sum (candidate 16189) 193 134 1278 := checked (by decide +kernel)
private theorem s16189x0_2 : Sum (candidate 16189) 1 326 (-1472) := join (a:=1) (n:=192) (m:=134) (z:=(-2750)) (w:=1278) s16189x0_1 s16189x1_2
private theorem p16189x0_1 : Sum (page 16189) 0 32 56923 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16189x1_2 : Sum (page 16189) 32 32 (-45879) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16189x2_3 : Sum (page 16189) 64 32 (-58496) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16189x1_3 : Sum (page 16189) 32 64 (-104375) := join (a:=32) (n:=32) (m:=32) (z:=(-45879)) (w:=(-58496)) p16189x1_2 p16189x2_3
private theorem p16189x0_3 : Sum (page 16189) 0 96 (-47452) := join (a:=0) (n:=32) (m:=64) (z:=56923) (w:=(-104375)) p16189x0_1 p16189x1_3
private theorem p16189x3_4 : Sum (page 16189) 96 32 41567 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16189x4_5 : Sum (page 16189) 128 32 6126 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16189x5_6 : Sum (page 16189) 160 25 16880 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16189x4_6 : Sum (page 16189) 128 57 23006 := join (a:=128) (n:=32) (m:=25) (z:=6126) (w:=16880) p16189x4_5 p16189x5_6
private theorem p16189x3_6 : Sum (page 16189) 96 89 64573 := join (a:=96) (n:=32) (m:=57) (z:=41567) (w:=23006) p16189x3_4 p16189x4_6
private theorem p16189x0_6 : Sum (page 16189) 0 185 17121 := join (a:=0) (n:=96) (m:=89) (z:=(-47452)) (w:=64573) p16189x0_3 p16189x3_6
private theorem r16189 : Mixed 16189 16190 := rect_one (certify (K:=326) (blocks:=185) (s:=(-1472)) (t:=17121) (by decide +kernel) s16189x0_2 p16189x0_6 (by decide +kernel))
private theorem g16189 : Mixed 16190 16193 := from_sparse (skip_interval (n:=3) (w:=0x1001202) (by decide +kernel))
private theorem s16193x0_1 : Sum (candidate 16193) 1 192 (-2724) := checked (by decide +kernel)
private theorem s16193x1_2 : Sum (candidate 16193) 193 133 1187 := checked (by decide +kernel)
private theorem s16193x0_2 : Sum (candidate 16193) 1 325 (-1537) := join (a:=1) (n:=192) (m:=133) (z:=(-2724)) (w:=1187) s16193x0_1 s16193x1_2
private theorem p16193x0_1 : Sum (page 16193) 0 32 56923 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16193x1_2 : Sum (page 16193) 32 32 (-45863) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16193x2_3 : Sum (page 16193) 64 32 (-58512) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16193x1_3 : Sum (page 16193) 32 64 (-104375) := join (a:=32) (n:=32) (m:=32) (z:=(-45863)) (w:=(-58512)) p16193x1_2 p16193x2_3
private theorem p16193x0_3 : Sum (page 16193) 0 96 (-47452) := join (a:=0) (n:=32) (m:=64) (z:=56923) (w:=(-104375)) p16193x0_1 p16193x1_3
private theorem p16193x3_4 : Sum (page 16193) 96 32 41532 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16193x4_5 : Sum (page 16193) 128 32 6147 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16193x5_6 : Sum (page 16193) 160 25 16911 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16193x4_6 : Sum (page 16193) 128 57 23058 := join (a:=128) (n:=32) (m:=25) (z:=6147) (w:=16911) p16193x4_5 p16193x5_6
private theorem p16193x3_6 : Sum (page 16193) 96 89 64590 := join (a:=96) (n:=32) (m:=57) (z:=41532) (w:=23058) p16193x3_4 p16193x4_6
private theorem p16193x0_6 : Sum (page 16193) 0 185 17138 := join (a:=0) (n:=96) (m:=89) (z:=(-47452)) (w:=64590) p16193x0_3 p16193x3_6
private theorem r16193 : Mixed 16193 16194 := rect_one (certify (K:=325) (blocks:=185) (s:=(-1537)) (t:=17138) (by decide +kernel) s16193x0_2 p16193x0_6 (by decide +kernel))
private theorem g16193 : Mixed 16194 16217 := from_sparse (skip_interval (n:=23) (w:=0x2006020f8101a0204840260202810060208820c202018100a02) (by decide +kernel))
private theorem s16217x0_1 : Sum (candidate 16217) 1 192 (-2687) := checked (by decide +kernel)
private theorem s16217x1_2 : Sum (candidate 16217) 193 133 1220 := checked (by decide +kernel)
private theorem s16217x0_2 : Sum (candidate 16217) 1 325 (-1467) := join (a:=1) (n:=192) (m:=133) (z:=(-2687)) (w:=1220) s16217x0_1 s16217x1_2
private theorem p16217x0_1 : Sum (page 16217) 0 32 56794 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16217x1_2 : Sum (page 16217) 32 32 (-45726) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16217x2_3 : Sum (page 16217) 64 32 (-58502) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16217x1_3 : Sum (page 16217) 32 64 (-104228) := join (a:=32) (n:=32) (m:=32) (z:=(-45726)) (w:=(-58502)) p16217x1_2 p16217x2_3
private theorem p16217x0_3 : Sum (page 16217) 0 96 (-47434) := join (a:=0) (n:=32) (m:=64) (z:=56794) (w:=(-104228)) p16217x0_1 p16217x1_3
private theorem p16217x3_4 : Sum (page 16217) 96 32 41441 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16217x4_5 : Sum (page 16217) 128 32 6198 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16217x5_6 : Sum (page 16217) 160 25 16863 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16217x4_6 : Sum (page 16217) 128 57 23061 := join (a:=128) (n:=32) (m:=25) (z:=6198) (w:=16863) p16217x4_5 p16217x5_6
private theorem p16217x3_6 : Sum (page 16217) 96 89 64502 := join (a:=96) (n:=32) (m:=57) (z:=41441) (w:=23061) p16217x3_4 p16217x4_6
private theorem p16217x0_6 : Sum (page 16217) 0 185 17068 := join (a:=0) (n:=96) (m:=89) (z:=(-47434)) (w:=64502) p16217x0_3 p16217x3_6
private theorem r16217 : Mixed 16217 16218 := rect_one (certify (K:=325) (blocks:=185) (s:=(-1467)) (t:=17068) (by decide +kernel) s16217x0_2 p16217x0_6 (by decide +kernel))
private theorem g16217 : Mixed 16218 16223 := from_sparse (skip_interval (n:=5) (w:=0x2018106202) (by decide +kernel))
private theorem s16223x0_1 : Sum (candidate 16223) 1 192 (-2704) := checked (by decide +kernel)
private theorem s16223x1_2 : Sum (candidate 16223) 193 133 1342 := checked (by decide +kernel)
private theorem s16223x0_2 : Sum (candidate 16223) 1 325 (-1362) := join (a:=1) (n:=192) (m:=133) (z:=(-2704)) (w:=1342) s16223x0_1 s16223x1_2
private theorem p16223x0_1 : Sum (page 16223) 0 32 56766 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16223x1_2 : Sum (page 16223) 32 32 (-45760) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16223x2_3 : Sum (page 16223) 64 32 (-58492) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16223x1_3 : Sum (page 16223) 32 64 (-104252) := join (a:=32) (n:=32) (m:=32) (z:=(-45760)) (w:=(-58492)) p16223x1_2 p16223x2_3
private theorem p16223x0_3 : Sum (page 16223) 0 96 (-47486) := join (a:=0) (n:=32) (m:=64) (z:=56766) (w:=(-104252)) p16223x0_1 p16223x1_3
private theorem p16223x3_4 : Sum (page 16223) 96 32 41459 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16223x4_5 : Sum (page 16223) 128 32 6107 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16223x5_6 : Sum (page 16223) 160 25 16883 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16223x4_6 : Sum (page 16223) 128 57 22990 := join (a:=128) (n:=32) (m:=25) (z:=6107) (w:=16883) p16223x4_5 p16223x5_6
private theorem p16223x3_6 : Sum (page 16223) 96 89 64449 := join (a:=96) (n:=32) (m:=57) (z:=41459) (w:=22990) p16223x3_4 p16223x4_6
private theorem p16223x0_6 : Sum (page 16223) 0 185 16963 := join (a:=0) (n:=96) (m:=89) (z:=(-47486)) (w:=64449) p16223x0_3 p16223x3_6
private theorem r16223 : Mixed 16223 16224 := rect_one (certify (K:=325) (blocks:=185) (s:=(-1362)) (t:=16963) (by decide +kernel) s16223x0_2 p16223x0_6 (by decide +kernel))
private theorem g16223 : Mixed 16224 16229 := from_sparse (skip_interval (n:=5) (w:=0x40d8083220) (by decide +kernel))
private theorem s16229x0_1 : Sum (candidate 16229) 1 192 (-2829) := checked (by decide +kernel)
private theorem s16229x1_2 : Sum (candidate 16229) 193 135 1398 := checked (by decide +kernel)
private theorem s16229x0_2 : Sum (candidate 16229) 1 327 (-1431) := join (a:=1) (n:=192) (m:=135) (z:=(-2829)) (w:=1398) s16229x0_1 s16229x1_2
private theorem p16229x0_1 : Sum (page 16229) 0 32 56744 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16229x1_2 : Sum (page 16229) 32 32 (-45753) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16229x2_3 : Sum (page 16229) 64 32 (-58379) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16229x1_3 : Sum (page 16229) 32 64 (-104132) := join (a:=32) (n:=32) (m:=32) (z:=(-45753)) (w:=(-58379)) p16229x1_2 p16229x2_3
private theorem p16229x0_3 : Sum (page 16229) 0 96 (-47388) := join (a:=0) (n:=32) (m:=64) (z:=56744) (w:=(-104132)) p16229x0_1 p16229x1_3
private theorem p16229x3_4 : Sum (page 16229) 96 32 41479 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16229x4_5 : Sum (page 16229) 128 32 6148 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16229x5_6 : Sum (page 16229) 160 24 12638 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16229x4_6 : Sum (page 16229) 128 56 18786 := join (a:=128) (n:=32) (m:=24) (z:=6148) (w:=12638) p16229x4_5 p16229x5_6
private theorem p16229x3_6 : Sum (page 16229) 96 88 60265 := join (a:=96) (n:=32) (m:=56) (z:=41479) (w:=18786) p16229x3_4 p16229x4_6
private theorem p16229x0_6 : Sum (page 16229) 0 184 12877 := join (a:=0) (n:=96) (m:=88) (z:=(-47388)) (w:=60265) p16229x0_3 p16229x3_6
private theorem r16229 : Mixed 16229 16230 := rect_one (certify (K:=327) (blocks:=184) (s:=(-1431)) (t:=12877) (by decide +kernel) s16229x0_2 p16229x0_6 (by decide +kernel))
private theorem g16229 : Mixed 16230 16231 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s16231x0_1 : Sum (candidate 16231) 1 192 (-2833) := checked (by decide +kernel)
private theorem s16231x1_2 : Sum (candidate 16231) 193 134 1361 := checked (by decide +kernel)
private theorem s16231x0_2 : Sum (candidate 16231) 1 326 (-1472) := join (a:=1) (n:=192) (m:=134) (z:=(-2833)) (w:=1361) s16231x0_1 s16231x1_2
private theorem p16231x0_1 : Sum (page 16231) 0 32 56750 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16231x1_2 : Sum (page 16231) 32 32 (-45791) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16231x2_3 : Sum (page 16231) 64 32 (-58312) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16231x1_3 : Sum (page 16231) 32 64 (-104103) := join (a:=32) (n:=32) (m:=32) (z:=(-45791)) (w:=(-58312)) p16231x1_2 p16231x2_3
private theorem p16231x0_3 : Sum (page 16231) 0 96 (-47353) := join (a:=0) (n:=32) (m:=64) (z:=56750) (w:=(-104103)) p16231x0_1 p16231x1_3
private theorem p16231x3_4 : Sum (page 16231) 96 32 41464 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16231x4_5 : Sum (page 16231) 128 32 6131 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16231x5_6 : Sum (page 16231) 160 24 12641 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16231x4_6 : Sum (page 16231) 128 56 18772 := join (a:=128) (n:=32) (m:=24) (z:=6131) (w:=12641) p16231x4_5 p16231x5_6
private theorem p16231x3_6 : Sum (page 16231) 96 88 60236 := join (a:=96) (n:=32) (m:=56) (z:=41464) (w:=18772) p16231x3_4 p16231x4_6
private theorem p16231x0_6 : Sum (page 16231) 0 184 12883 := join (a:=0) (n:=96) (m:=88) (z:=(-47353)) (w:=60236) p16231x0_3 p16231x3_6
private theorem r16231 : Mixed 16231 16232 := rect_one (certify (K:=326) (blocks:=184) (s:=(-1472)) (t:=12883) (by decide +kernel) s16231x0_2 p16231x0_6 (by decide +kernel))
private theorem g16231 : Mixed 16232 16249 := from_sparse (skip_interval (n:=17) (w:=0x803808120412808da10018081a04028080608) (by decide +kernel))
private theorem s16249x0_1 : Sum (candidate 16249) 1 192 (-2788) := checked (by decide +kernel)
private theorem s16249x1_2 : Sum (candidate 16249) 193 134 1339 := checked (by decide +kernel)
private theorem s16249x0_2 : Sum (candidate 16249) 1 326 (-1449) := join (a:=1) (n:=192) (m:=134) (z:=(-2788)) (w:=1339) s16249x0_1 s16249x1_2
private theorem p16249x0_1 : Sum (page 16249) 0 32 56710 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16249x1_2 : Sum (page 16249) 32 32 (-45699) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16249x2_3 : Sum (page 16249) 64 32 (-58317) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16249x1_3 : Sum (page 16249) 32 64 (-104016) := join (a:=32) (n:=32) (m:=32) (z:=(-45699)) (w:=(-58317)) p16249x1_2 p16249x2_3
private theorem p16249x0_3 : Sum (page 16249) 0 96 (-47306) := join (a:=0) (n:=32) (m:=64) (z:=56710) (w:=(-104016)) p16249x0_1 p16249x1_3
private theorem p16249x3_4 : Sum (page 16249) 96 32 41352 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16249x4_5 : Sum (page 16249) 128 32 6146 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16249x5_6 : Sum (page 16249) 160 24 12668 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16249x4_6 : Sum (page 16249) 128 56 18814 := join (a:=128) (n:=32) (m:=24) (z:=6146) (w:=12668) p16249x4_5 p16249x5_6
private theorem p16249x3_6 : Sum (page 16249) 96 88 60166 := join (a:=96) (n:=32) (m:=56) (z:=41352) (w:=18814) p16249x3_4 p16249x4_6
private theorem p16249x0_6 : Sum (page 16249) 0 184 12860 := join (a:=0) (n:=96) (m:=88) (z:=(-47306)) (w:=60166) p16249x0_3 p16249x3_6
private theorem r16249 : Mixed 16249 16250 := rect_one (certify (K:=326) (blocks:=184) (s:=(-1449)) (t:=12860) (by decide +kernel) s16249x0_2 p16249x0_6 (by decide +kernel))
private theorem g16249 : Mixed 16250 16253 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s16253x0_1 : Sum (candidate 16253) 1 192 (-2737) := checked (by decide +kernel)
private theorem s16253x1_2 : Sum (candidate 16253) 193 134 1236 := checked (by decide +kernel)
private theorem s16253x0_2 : Sum (candidate 16253) 1 326 (-1501) := join (a:=1) (n:=192) (m:=134) (z:=(-2737)) (w:=1236) s16253x0_1 s16253x1_2
private theorem p16253x0_1 : Sum (page 16253) 0 32 56688 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16253x1_2 : Sum (page 16253) 32 32 (-45619) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16253x2_3 : Sum (page 16253) 64 32 (-58327) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16253x1_3 : Sum (page 16253) 32 64 (-103946) := join (a:=32) (n:=32) (m:=32) (z:=(-45619)) (w:=(-58327)) p16253x1_2 p16253x2_3
private theorem p16253x0_3 : Sum (page 16253) 0 96 (-47258) := join (a:=0) (n:=32) (m:=64) (z:=56688) (w:=(-103946)) p16253x0_1 p16253x1_3
private theorem p16253x3_4 : Sum (page 16253) 96 32 41350 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16253x4_5 : Sum (page 16253) 128 32 6196 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16253x5_6 : Sum (page 16253) 160 24 12624 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16253x4_6 : Sum (page 16253) 128 56 18820 := join (a:=128) (n:=32) (m:=24) (z:=6196) (w:=12624) p16253x4_5 p16253x5_6
private theorem p16253x3_6 : Sum (page 16253) 96 88 60170 := join (a:=96) (n:=32) (m:=56) (z:=41350) (w:=18820) p16253x3_4 p16253x4_6
private theorem p16253x0_6 : Sum (page 16253) 0 184 12912 := join (a:=0) (n:=96) (m:=88) (z:=(-47258)) (w:=60170) p16253x0_3 p16253x3_6
private theorem r16253 : Mixed 16253 16254 := rect_one (certify (K:=326) (blocks:=184) (s:=(-1501)) (t:=12912) (by decide +kernel) s16253x0_2 p16253x0_6 (by decide +kernel))
private theorem g16253 : Mixed 16254 16267 := from_sparse (skip_interval (n:=13) (w:=0x2028201202038108e02019fc0a02) (by decide +kernel))
private theorem s16267x0_1 : Sum (candidate 16267) 1 192 (-2434) := checked (by decide +kernel)
private theorem s16267x1_2 : Sum (candidate 16267) 193 134 1066 := checked (by decide +kernel)
private theorem s16267x0_2 : Sum (candidate 16267) 1 326 (-1368) := join (a:=1) (n:=192) (m:=134) (z:=(-2434)) (w:=1066) s16267x0_1 s16267x1_2
private theorem p16267x0_1 : Sum (page 16267) 0 32 56599 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16267x1_2 : Sum (page 16267) 32 32 (-45586) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16267x2_3 : Sum (page 16267) 64 32 (-58259) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16267x1_3 : Sum (page 16267) 32 64 (-103845) := join (a:=32) (n:=32) (m:=32) (z:=(-45586)) (w:=(-58259)) p16267x1_2 p16267x2_3
private theorem p16267x0_3 : Sum (page 16267) 0 96 (-47246) := join (a:=0) (n:=32) (m:=64) (z:=56599) (w:=(-103845)) p16267x0_1 p16267x1_3
private theorem p16267x3_4 : Sum (page 16267) 96 32 41310 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16267x4_5 : Sum (page 16267) 128 32 6103 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16267x5_6 : Sum (page 16267) 160 24 12612 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16267x4_6 : Sum (page 16267) 128 56 18715 := join (a:=128) (n:=32) (m:=24) (z:=6103) (w:=12612) p16267x4_5 p16267x5_6
private theorem p16267x3_6 : Sum (page 16267) 96 88 60025 := join (a:=96) (n:=32) (m:=56) (z:=41310) (w:=18715) p16267x3_4 p16267x4_6
private theorem p16267x0_6 : Sum (page 16267) 0 184 12779 := join (a:=0) (n:=96) (m:=88) (z:=(-47246)) (w:=60025) p16267x0_3 p16267x3_6
private theorem r16267 : Mixed 16267 16268 := rect_one (certify (K:=326) (blocks:=184) (s:=(-1368)) (t:=12779) (by decide +kernel) s16267x0_2 p16267x0_6 (by decide +kernel))
private theorem g16267 : Mixed 16268 16273 := from_sparse (skip_interval (n:=5) (w:=0x101a8080604) (by decide +kernel))
private theorem s16273x0_1 : Sum (candidate 16273) 1 192 (-2459) := checked (by decide +kernel)
private theorem s16273x1_2 : Sum (candidate 16273) 193 134 1218 := checked (by decide +kernel)
private theorem s16273x0_2 : Sum (candidate 16273) 1 326 (-1241) := join (a:=1) (n:=192) (m:=134) (z:=(-2459)) (w:=1218) s16273x0_1 s16273x1_2
private theorem p16273x0_1 : Sum (page 16273) 0 32 56580 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16273x1_2 : Sum (page 16273) 32 32 (-45564) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16273x2_3 : Sum (page 16273) 64 32 (-58334) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16273x1_3 : Sum (page 16273) 32 64 (-103898) := join (a:=32) (n:=32) (m:=32) (z:=(-45564)) (w:=(-58334)) p16273x1_2 p16273x2_3
private theorem p16273x0_3 : Sum (page 16273) 0 96 (-47318) := join (a:=0) (n:=32) (m:=64) (z:=56580) (w:=(-103898)) p16273x0_1 p16273x1_3
private theorem p16273x3_4 : Sum (page 16273) 96 32 41267 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16273x4_5 : Sum (page 16273) 128 32 6127 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16273x5_6 : Sum (page 16273) 160 24 12576 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16273x4_6 : Sum (page 16273) 128 56 18703 := join (a:=128) (n:=32) (m:=24) (z:=6127) (w:=12576) p16273x4_5 p16273x5_6
private theorem p16273x3_6 : Sum (page 16273) 96 88 59970 := join (a:=96) (n:=32) (m:=56) (z:=41267) (w:=18703) p16273x3_4 p16273x4_6
private theorem p16273x0_6 : Sum (page 16273) 0 184 12652 := join (a:=0) (n:=96) (m:=88) (z:=(-47318)) (w:=59970) p16273x0_3 p16273x3_6
private theorem r16273 : Mixed 16273 16274 := rect_one (certify (K:=326) (blocks:=184) (s:=(-1241)) (t:=12652) (by decide +kernel) s16273x0_2 p16273x0_6 (by decide +kernel))
private theorem g16273 : Mixed 16274 16301 := from_sparse (skip_interval (n:=27) (w:=0x101202158200a02018101602038800602028102602218209202148100602) (by decide +kernel))
private theorem s16301x0_1 : Sum (candidate 16301) 1 192 (-2807) := checked (by decide +kernel)
private theorem s16301x1_2 : Sum (candidate 16301) 193 133 1404 := checked (by decide +kernel)
private theorem s16301x0_2 : Sum (candidate 16301) 1 325 (-1403) := join (a:=1) (n:=192) (m:=133) (z:=(-2807)) (w:=1404) s16301x0_1 s16301x1_2
private theorem p16301x0_1 : Sum (page 16301) 0 32 56528 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16301x1_2 : Sum (page 16301) 32 32 (-45597) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16301x2_3 : Sum (page 16301) 64 32 (-58162) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16301x1_3 : Sum (page 16301) 32 64 (-103759) := join (a:=32) (n:=32) (m:=32) (z:=(-45597)) (w:=(-58162)) p16301x1_2 p16301x2_3
private theorem p16301x0_3 : Sum (page 16301) 0 96 (-47231) := join (a:=0) (n:=32) (m:=64) (z:=56528) (w:=(-103759)) p16301x0_1 p16301x1_3
private theorem p16301x3_4 : Sum (page 16301) 96 32 41257 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16301x4_5 : Sum (page 16301) 128 32 6144 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16301x5_6 : Sum (page 16301) 160 24 12609 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16301x4_6 : Sum (page 16301) 128 56 18753 := join (a:=128) (n:=32) (m:=24) (z:=6144) (w:=12609) p16301x4_5 p16301x5_6
private theorem p16301x3_6 : Sum (page 16301) 96 88 60010 := join (a:=96) (n:=32) (m:=56) (z:=41257) (w:=18753) p16301x3_4 p16301x4_6
private theorem p16301x0_6 : Sum (page 16301) 0 184 12779 := join (a:=0) (n:=96) (m:=88) (z:=(-47231)) (w:=60010) p16301x0_3 p16301x3_6
private theorem r16301 : Mixed 16301 16302 := rect_one (certify (K:=325) (blocks:=184) (s:=(-1403)) (t:=12779) (by decide +kernel) s16301x0_2 p16301x0_6 (by decide +kernel))
private theorem g16301 : Mixed 16302 16319 := from_sparse (skip_interval (n:=17) (w:=0x2048100a02058200602178102e02018400e02) (by decide +kernel))
private theorem s16319x0_1 : Sum (candidate 16319) 1 192 (-2784) := checked (by decide +kernel)
private theorem s16319x1_2 : Sum (candidate 16319) 193 133 1325 := checked (by decide +kernel)
private theorem s16319x0_2 : Sum (candidate 16319) 1 325 (-1459) := join (a:=1) (n:=192) (m:=133) (z:=(-2784)) (w:=1325) s16319x0_1 s16319x1_2
private theorem p16319x0_1 : Sum (page 16319) 0 32 56453 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16319x1_2 : Sum (page 16319) 32 32 (-45386) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16319x2_3 : Sum (page 16319) 64 32 (-58143) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16319x1_3 : Sum (page 16319) 32 64 (-103529) := join (a:=32) (n:=32) (m:=32) (z:=(-45386)) (w:=(-58143)) p16319x1_2 p16319x2_3
private theorem p16319x0_3 : Sum (page 16319) 0 96 (-47076) := join (a:=0) (n:=32) (m:=64) (z:=56453) (w:=(-103529)) p16319x0_1 p16319x1_3
private theorem p16319x3_4 : Sum (page 16319) 96 32 41234 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16319x4_5 : Sum (page 16319) 128 32 6132 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16319x5_6 : Sum (page 16319) 160 24 12545 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16319x4_6 : Sum (page 16319) 128 56 18677 := join (a:=128) (n:=32) (m:=24) (z:=6132) (w:=12545) p16319x4_5 p16319x5_6
private theorem p16319x3_6 : Sum (page 16319) 96 88 59911 := join (a:=96) (n:=32) (m:=56) (z:=41234) (w:=18677) p16319x3_4 p16319x4_6
private theorem p16319x0_6 : Sum (page 16319) 0 184 12835 := join (a:=0) (n:=96) (m:=88) (z:=(-47076)) (w:=59911) p16319x0_3 p16319x3_6
private theorem r16319 : Mixed 16319 16320 := rect_one (certify (K:=325) (blocks:=184) (s:=(-1459)) (t:=12835) (by decide +kernel) s16319x0_2 p16319x0_6 (by decide +kernel))
private theorem g16319 : Mixed 16320 16333 := from_sparse (skip_interval (n:=13) (w:=0x40380806080e8083204018082640) (by decide +kernel))
private theorem s16333x0_1 : Sum (candidate 16333) 1 192 (-2398) := checked (by decide +kernel)
private theorem s16333x1_2 : Sum (candidate 16333) 193 132 965 := checked (by decide +kernel)
private theorem s16333x0_2 : Sum (candidate 16333) 1 324 (-1433) := join (a:=1) (n:=192) (m:=132) (z:=(-2398)) (w:=965) s16333x0_1 s16333x1_2
private theorem p16333x0_1 : Sum (page 16333) 0 32 56340 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16333x1_2 : Sum (page 16333) 32 32 (-45484) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16333x2_3 : Sum (page 16333) 64 32 (-57917) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16333x1_3 : Sum (page 16333) 32 64 (-103401) := join (a:=32) (n:=32) (m:=32) (z:=(-45484)) (w:=(-57917)) p16333x1_2 p16333x2_3
private theorem p16333x0_3 : Sum (page 16333) 0 96 (-47061) := join (a:=0) (n:=32) (m:=64) (z:=56340) (w:=(-103401)) p16333x0_1 p16333x1_3
private theorem p16333x3_4 : Sum (page 16333) 96 32 41161 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16333x4_5 : Sum (page 16333) 128 32 6087 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16333x5_6 : Sum (page 16333) 160 24 12587 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16333x4_6 : Sum (page 16333) 128 56 18674 := join (a:=128) (n:=32) (m:=24) (z:=6087) (w:=12587) p16333x4_5 p16333x5_6
private theorem p16333x3_6 : Sum (page 16333) 96 88 59835 := join (a:=96) (n:=32) (m:=56) (z:=41161) (w:=18674) p16333x3_4 p16333x4_6
private theorem p16333x0_6 : Sum (page 16333) 0 184 12774 := join (a:=0) (n:=96) (m:=88) (z:=(-47061)) (w:=59835) p16333x0_3 p16333x3_6
private theorem r16333 : Mixed 16333 16334 := rect_one (certify (K:=324) (blocks:=184) (s:=(-1433)) (t:=12774) (by decide +kernel) s16333x0_2 p16333x0_6 (by decide +kernel))
private theorem g16333 : Mixed 16334 16339 := from_sparse (skip_interval (n:=5) (w:=0x2088403602) (by decide +kernel))
private theorem s16339x0_1 : Sum (candidate 16339) 1 192 (-2265) := checked (by decide +kernel)
private theorem s16339x1_2 : Sum (candidate 16339) 193 132 925 := checked (by decide +kernel)
private theorem s16339x0_2 : Sum (candidate 16339) 1 324 (-1340) := join (a:=1) (n:=192) (m:=132) (z:=(-2265)) (w:=925) s16339x0_1 s16339x1_2
private theorem p16339x0_1 : Sum (page 16339) 0 32 56341 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16339x1_2 : Sum (page 16339) 32 32 (-45401) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16339x2_3 : Sum (page 16339) 64 32 (-58002) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16339x1_3 : Sum (page 16339) 32 64 (-103403) := join (a:=32) (n:=32) (m:=32) (z:=(-45401)) (w:=(-58002)) p16339x1_2 p16339x2_3
private theorem p16339x0_3 : Sum (page 16339) 0 96 (-47062) := join (a:=0) (n:=32) (m:=64) (z:=56341) (w:=(-103403)) p16339x0_1 p16339x1_3
private theorem p16339x3_4 : Sum (page 16339) 96 32 41103 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16339x4_5 : Sum (page 16339) 128 32 6075 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16339x5_6 : Sum (page 16339) 160 24 12565 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16339x4_6 : Sum (page 16339) 128 56 18640 := join (a:=128) (n:=32) (m:=24) (z:=6075) (w:=12565) p16339x4_5 p16339x5_6
private theorem p16339x3_6 : Sum (page 16339) 96 88 59743 := join (a:=96) (n:=32) (m:=56) (z:=41103) (w:=18640) p16339x3_4 p16339x4_6
private theorem p16339x0_6 : Sum (page 16339) 0 184 12681 := join (a:=0) (n:=96) (m:=88) (z:=(-47062)) (w:=59743) p16339x0_3 p16339x3_6
private theorem r16339 : Mixed 16339 16340 := rect_one (certify (K:=324) (blocks:=184) (s:=(-1340)) (t:=12681) (by decide +kernel) s16339x0_2 p16339x0_6 (by decide +kernel))
private theorem g16339 : Mixed 16340 16349 := from_sparse (skip_interval (n:=9) (w:=0x4018080a081d8080604) (by decide +kernel))
private theorem s16349x0_1 : Sum (candidate 16349) 1 192 (-2431) := checked (by decide +kernel)
private theorem s16349x1_2 : Sum (candidate 16349) 193 132 1061 := checked (by decide +kernel)
private theorem s16349x0_2 : Sum (candidate 16349) 1 324 (-1370) := join (a:=1) (n:=192) (m:=132) (z:=(-2431)) (w:=1061) s16349x0_1 s16349x1_2
private theorem p16349x0_1 : Sum (page 16349) 0 32 56288 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16349x1_2 : Sum (page 16349) 32 32 (-45400) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16349x2_3 : Sum (page 16349) 64 32 (-57945) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16349x1_3 : Sum (page 16349) 32 64 (-103345) := join (a:=32) (n:=32) (m:=32) (z:=(-45400)) (w:=(-57945)) p16349x1_2 p16349x2_3
private theorem p16349x0_3 : Sum (page 16349) 0 96 (-47057) := join (a:=0) (n:=32) (m:=64) (z:=56288) (w:=(-103345)) p16349x0_1 p16349x1_3
private theorem p16349x3_4 : Sum (page 16349) 96 32 41124 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16349x4_5 : Sum (page 16349) 128 32 6082 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16349x5_6 : Sum (page 16349) 160 24 12562 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16349x4_6 : Sum (page 16349) 128 56 18644 := join (a:=128) (n:=32) (m:=24) (z:=6082) (w:=12562) p16349x4_5 p16349x5_6
private theorem p16349x3_6 : Sum (page 16349) 96 88 59768 := join (a:=96) (n:=32) (m:=56) (z:=41124) (w:=18644) p16349x3_4 p16349x4_6
private theorem p16349x0_6 : Sum (page 16349) 0 184 12711 := join (a:=0) (n:=96) (m:=88) (z:=(-47057)) (w:=59768) p16349x0_3 p16349x3_6
private theorem r16349 : Mixed 16349 16350 := rect_one (certify (K:=324) (blocks:=184) (s:=(-1370)) (t:=12711) (by decide +kernel) s16349x0_2 p16349x0_6 (by decide +kernel))
private theorem g16349 : Mixed 16350 16361 := from_sparse (skip_interval (n:=11) (w:=0x200602058100a0204880a602) (by decide +kernel))
private theorem s16361x0_1 : Sum (candidate 16361) 1 192 (-2587) := checked (by decide +kernel)
private theorem s16361x1_2 : Sum (candidate 16361) 193 132 1224 := checked (by decide +kernel)
private theorem s16361x0_2 : Sum (candidate 16361) 1 324 (-1363) := join (a:=1) (n:=192) (m:=132) (z:=(-2587)) (w:=1224) s16361x0_1 s16361x1_2
private theorem p16361x0_1 : Sum (page 16361) 0 32 56353 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16361x1_2 : Sum (page 16361) 32 32 (-45451) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16361x2_3 : Sum (page 16361) 64 32 (-57965) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16361x1_3 : Sum (page 16361) 32 64 (-103416) := join (a:=32) (n:=32) (m:=32) (z:=(-45451)) (w:=(-57965)) p16361x1_2 p16361x2_3
private theorem p16361x0_3 : Sum (page 16361) 0 96 (-47063) := join (a:=0) (n:=32) (m:=64) (z:=56353) (w:=(-103416)) p16361x0_1 p16361x1_3
private theorem p16361x3_4 : Sum (page 16361) 96 32 41069 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16361x4_5 : Sum (page 16361) 128 32 6141 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16361x5_6 : Sum (page 16361) 160 24 12557 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16361x4_6 : Sum (page 16361) 128 56 18698 := join (a:=128) (n:=32) (m:=24) (z:=6141) (w:=12557) p16361x4_5 p16361x5_6
private theorem p16361x3_6 : Sum (page 16361) 96 88 59767 := join (a:=96) (n:=32) (m:=56) (z:=41069) (w:=18698) p16361x3_4 p16361x4_6
private theorem p16361x0_6 : Sum (page 16361) 0 184 12704 := join (a:=0) (n:=96) (m:=88) (z:=(-47063)) (w:=59767) p16361x0_3 p16361x3_6
private theorem r16361 : Mixed 16361 16362 := rect_one (certify (K:=324) (blocks:=184) (s:=(-1363)) (t:=12704) (by decide +kernel) s16361x0_2 p16361x0_6 (by decide +kernel))
private theorem g16361 : Mixed 16362 16363 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s16363x0_1 : Sum (candidate 16363) 1 192 (-2528) := checked (by decide +kernel)
private theorem s16363x1_2 : Sum (candidate 16363) 193 132 1244 := checked (by decide +kernel)
private theorem s16363x0_2 : Sum (candidate 16363) 1 324 (-1284) := join (a:=1) (n:=192) (m:=132) (z:=(-2528)) (w:=1244) s16363x0_1 s16363x1_2
private theorem p16363x0_1 : Sum (page 16363) 0 32 56264 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16363x1_2 : Sum (page 16363) 32 32 (-45352) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16363x2_3 : Sum (page 16363) 64 32 (-57980) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16363x1_3 : Sum (page 16363) 32 64 (-103332) := join (a:=32) (n:=32) (m:=32) (z:=(-45352)) (w:=(-57980)) p16363x1_2 p16363x2_3
private theorem p16363x0_3 : Sum (page 16363) 0 96 (-47068) := join (a:=0) (n:=32) (m:=64) (z:=56264) (w:=(-103332)) p16363x0_1 p16363x1_3
private theorem p16363x3_4 : Sum (page 16363) 96 32 41033 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16363x4_5 : Sum (page 16363) 128 32 6126 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16363x5_6 : Sum (page 16363) 160 24 12534 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16363x4_6 : Sum (page 16363) 128 56 18660 := join (a:=128) (n:=32) (m:=24) (z:=6126) (w:=12534) p16363x4_5 p16363x5_6
private theorem p16363x3_6 : Sum (page 16363) 96 88 59693 := join (a:=96) (n:=32) (m:=56) (z:=41033) (w:=18660) p16363x3_4 p16363x4_6
private theorem p16363x0_6 : Sum (page 16363) 0 184 12625 := join (a:=0) (n:=96) (m:=88) (z:=(-47068)) (w:=59693) p16363x0_3 p16363x3_6
private theorem r16363 : Mixed 16363 16364 := rect_one (certify (K:=324) (blocks:=184) (s:=(-1284)) (t:=12625) (by decide +kernel) s16363x0_2 p16363x0_6 (by decide +kernel))
private theorem g16363 : Mixed 16364 16369 := from_sparse (skip_interval (n:=5) (w:=0x10068080604) (by decide +kernel))
private theorem s16369x0_1 : Sum (candidate 16369) 1 192 (-2724) := checked (by decide +kernel)
private theorem s16369x1_2 : Sum (candidate 16369) 193 132 1382 := checked (by decide +kernel)
private theorem s16369x0_2 : Sum (candidate 16369) 1 324 (-1342) := join (a:=1) (n:=192) (m:=132) (z:=(-2724)) (w:=1382) s16369x0_1 s16369x1_2
private theorem p16369x0_1 : Sum (page 16369) 0 32 56275 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16369x1_2 : Sum (page 16369) 32 32 (-45313) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16369x2_3 : Sum (page 16369) 64 32 (-57855) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16369x1_3 : Sum (page 16369) 32 64 (-103168) := join (a:=32) (n:=32) (m:=32) (z:=(-45313)) (w:=(-57855)) p16369x1_2 p16369x2_3
private theorem p16369x0_3 : Sum (page 16369) 0 96 (-46893) := join (a:=0) (n:=32) (m:=64) (z:=56275) (w:=(-103168)) p16369x0_1 p16369x1_3
private theorem p16369x3_4 : Sum (page 16369) 96 32 41043 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16369x4_5 : Sum (page 16369) 128 32 6069 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16369x5_6 : Sum (page 16369) 160 24 12464 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16369x4_6 : Sum (page 16369) 128 56 18533 := join (a:=128) (n:=32) (m:=24) (z:=6069) (w:=12464) p16369x4_5 p16369x5_6
private theorem p16369x3_6 : Sum (page 16369) 96 88 59576 := join (a:=96) (n:=32) (m:=56) (z:=41043) (w:=18533) p16369x3_4 p16369x4_6
private theorem p16369x0_6 : Sum (page 16369) 0 184 12683 := join (a:=0) (n:=96) (m:=88) (z:=(-46893)) (w:=59576) p16369x0_3 p16369x3_6
private theorem r16369 : Mixed 16369 16370 := rect_one (certify (K:=324) (blocks:=184) (s:=(-1342)) (t:=12683) (by decide +kernel) s16369x0_2 p16369x0_6 (by decide +kernel))
private theorem g16369 : Mixed 16370 16381 := from_sparse (skip_interval (n:=11) (w:=0x10160201820fa02038101202) (by decide +kernel))
private theorem s16381x0_1 : Sum (candidate 16381) 1 192 (-2657) := checked (by decide +kernel)
private theorem s16381x1_2 : Sum (candidate 16381) 193 131 1287 := checked (by decide +kernel)
private theorem s16381x0_2 : Sum (candidate 16381) 1 323 (-1370) := join (a:=1) (n:=192) (m:=131) (z:=(-2657)) (w:=1287) s16381x0_1 s16381x1_2
private theorem p16381x0_1 : Sum (page 16381) 0 32 56225 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16381x1_2 : Sum (page 16381) 32 32 (-45288) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16381x2_3 : Sum (page 16381) 64 32 (-57866) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16381x1_3 : Sum (page 16381) 32 64 (-103154) := join (a:=32) (n:=32) (m:=32) (z:=(-45288)) (w:=(-57866)) p16381x1_2 p16381x2_3
private theorem p16381x0_3 : Sum (page 16381) 0 96 (-46929) := join (a:=0) (n:=32) (m:=64) (z:=56225) (w:=(-103154)) p16381x0_1 p16381x1_3
private theorem p16381x3_4 : Sum (page 16381) 96 32 41036 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16381x4_5 : Sum (page 16381) 128 32 6034 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16381x5_6 : Sum (page 16381) 160 24 12535 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16381x4_6 : Sum (page 16381) 128 56 18569 := join (a:=128) (n:=32) (m:=24) (z:=6034) (w:=12535) p16381x4_5 p16381x5_6
private theorem p16381x3_6 : Sum (page 16381) 96 88 59605 := join (a:=96) (n:=32) (m:=56) (z:=41036) (w:=18569) p16381x3_4 p16381x4_6
private theorem p16381x0_6 : Sum (page 16381) 0 184 12676 := join (a:=0) (n:=96) (m:=88) (z:=(-46929)) (w:=59605) p16381x0_3 p16381x3_6
private theorem r16381 : Mixed 16381 16382 := rect_one (certify (K:=323) (blocks:=184) (s:=(-1370)) (t:=12676) (by decide +kernel) s16381x0_2 p16381x0_6 (by decide +kernel))
private theorem g16381 : Mixed 16382 16384 := from_sparse (skip_interval (n:=2) (w:=0x602) (by decide +kernel))
private theorem r16384 : Mixed 16384 16385 := from_sparse old_single
private theorem g16384 : Mixed 16385 16411 := from_sparse (skip_interval (n:=26) (w:=0x43d040240405020bc04030807c04130200c046104094041b0201c0405) (by decide +kernel))
private theorem s16411x0_1 : Sum (candidate 16411) 1 192 (-2320) := checked (by decide +kernel)
private theorem s16411x1_2 : Sum (candidate 16411) 193 133 1013 := checked (by decide +kernel)
private theorem s16411x0_2 : Sum (candidate 16411) 1 325 (-1307) := join (a:=1) (n:=192) (m:=133) (z:=(-2320)) (w:=1013) s16411x0_1 s16411x1_2
private theorem p16411x0_1 : Sum (page 16411) 0 32 56152 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16411x1_2 : Sum (page 16411) 32 32 (-45265) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16411x2_3 : Sum (page 16411) 64 32 (-57756) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16411x1_3 : Sum (page 16411) 32 64 (-103021) := join (a:=32) (n:=32) (m:=32) (z:=(-45265)) (w:=(-57756)) p16411x1_2 p16411x2_3
private theorem p16411x0_3 : Sum (page 16411) 0 96 (-46869) := join (a:=0) (n:=32) (m:=64) (z:=56152) (w:=(-103021)) p16411x0_1 p16411x1_3
private theorem p16411x3_4 : Sum (page 16411) 96 32 40948 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16411x4_5 : Sum (page 16411) 128 32 6079 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16411x5_6 : Sum (page 16411) 160 23 8625 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16411x4_6 : Sum (page 16411) 128 55 14704 := join (a:=128) (n:=32) (m:=23) (z:=6079) (w:=8625) p16411x4_5 p16411x5_6
private theorem p16411x3_6 : Sum (page 16411) 96 87 55652 := join (a:=96) (n:=32) (m:=55) (z:=40948) (w:=14704) p16411x3_4 p16411x4_6
private theorem p16411x0_6 : Sum (page 16411) 0 183 8783 := join (a:=0) (n:=96) (m:=87) (z:=(-46869)) (w:=55652) p16411x0_3 p16411x3_6
private theorem r16411 : Mixed 16411 16412 := rect_one (certify (K:=325) (blocks:=183) (s:=(-1307)) (t:=8783) (by decide +kernel) s16411x0_2 p16411x0_6 (by decide +kernel))
private theorem g16411 : Mixed 16412 16417 := from_sparse (skip_interval (n:=5) (w:=0x20028080604) (by decide +kernel))
private theorem s16417x0_1 : Sum (candidate 16417) 1 192 (-2291) := checked (by decide +kernel)
private theorem s16417x1_2 : Sum (candidate 16417) 193 133 1025 := checked (by decide +kernel)
private theorem s16417x0_2 : Sum (candidate 16417) 1 325 (-1266) := join (a:=1) (n:=192) (m:=133) (z:=(-2291)) (w:=1025) s16417x0_1 s16417x1_2
private theorem p16417x0_1 : Sum (page 16417) 0 32 56066 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16417x1_2 : Sum (page 16417) 32 32 (-45187) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16417x2_3 : Sum (page 16417) 64 32 (-57709) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16417x1_3 : Sum (page 16417) 32 64 (-102896) := join (a:=32) (n:=32) (m:=32) (z:=(-45187)) (w:=(-57709)) p16417x1_2 p16417x2_3
private theorem p16417x0_3 : Sum (page 16417) 0 96 (-46830) := join (a:=0) (n:=32) (m:=64) (z:=56066) (w:=(-102896)) p16417x0_1 p16417x1_3
private theorem p16417x3_4 : Sum (page 16417) 96 32 40934 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16417x4_5 : Sum (page 16417) 128 32 6056 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16417x5_6 : Sum (page 16417) 160 23 8582 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16417x4_6 : Sum (page 16417) 128 55 14638 := join (a:=128) (n:=32) (m:=23) (z:=6056) (w:=8582) p16417x4_5 p16417x5_6
private theorem p16417x3_6 : Sum (page 16417) 96 87 55572 := join (a:=96) (n:=32) (m:=55) (z:=40934) (w:=14638) p16417x3_4 p16417x4_6
private theorem p16417x0_6 : Sum (page 16417) 0 183 8742 := join (a:=0) (n:=96) (m:=87) (z:=(-46830)) (w:=55572) p16417x0_3 p16417x3_6
private theorem r16417 : Mixed 16417 16418 := rect_one (certify (K:=325) (blocks:=183) (s:=(-1266)) (t:=8742) (by decide +kernel) s16417x0_2 p16417x0_6 (by decide +kernel))
private theorem g16417 : Mixed 16418 16421 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s16421x0_1 : Sum (candidate 16421) 1 192 (-2317) := checked (by decide +kernel)
private theorem s16421x1_2 : Sum (candidate 16421) 193 132 1091 := checked (by decide +kernel)
private theorem s16421x0_2 : Sum (candidate 16421) 1 324 (-1226) := join (a:=1) (n:=192) (m:=132) (z:=(-2317)) (w:=1091) s16421x0_1 s16421x1_2
private theorem p16421x0_1 : Sum (page 16421) 0 32 56093 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16421x1_2 : Sum (page 16421) 32 32 (-45205) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16421x2_3 : Sum (page 16421) 64 32 (-57771) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16421x1_3 : Sum (page 16421) 32 64 (-102976) := join (a:=32) (n:=32) (m:=32) (z:=(-45205)) (w:=(-57771)) p16421x1_2 p16421x2_3
private theorem p16421x0_3 : Sum (page 16421) 0 96 (-46883) := join (a:=0) (n:=32) (m:=64) (z:=56093) (w:=(-102976)) p16421x0_1 p16421x1_3
private theorem p16421x3_4 : Sum (page 16421) 96 32 40902 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16421x4_5 : Sum (page 16421) 128 32 6058 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16421x5_6 : Sum (page 16421) 160 23 8602 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16421x4_6 : Sum (page 16421) 128 55 14660 := join (a:=128) (n:=32) (m:=23) (z:=6058) (w:=8602) p16421x4_5 p16421x5_6
private theorem p16421x3_6 : Sum (page 16421) 96 87 55562 := join (a:=96) (n:=32) (m:=55) (z:=40902) (w:=14660) p16421x3_4 p16421x4_6
private theorem p16421x0_6 : Sum (page 16421) 0 183 8679 := join (a:=0) (n:=96) (m:=87) (z:=(-46883)) (w:=55562) p16421x0_3 p16421x3_6
private theorem r16421 : Mixed 16421 16422 := rect_one (certify (K:=324) (blocks:=183) (s:=(-1226)) (t:=8679) (by decide +kernel) s16421x0_2 p16421x0_6 (by decide +kernel))
private theorem g16421 : Mixed 16422 16427 := from_sparse (skip_interval (n:=5) (w:=0x2048201602) (by decide +kernel))
private theorem s16427x0_1 : Sum (candidate 16427) 1 192 (-2465) := checked (by decide +kernel)
private theorem s16427x1_2 : Sum (candidate 16427) 193 132 1204 := checked (by decide +kernel)
private theorem s16427x0_2 : Sum (candidate 16427) 1 324 (-1261) := join (a:=1) (n:=192) (m:=132) (z:=(-2465)) (w:=1204) s16427x0_1 s16427x1_2
private theorem p16427x0_1 : Sum (page 16427) 0 32 56056 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16427x1_2 : Sum (page 16427) 32 32 (-45208) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16427x2_3 : Sum (page 16427) 64 32 (-57694) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16427x1_3 : Sum (page 16427) 32 64 (-102902) := join (a:=32) (n:=32) (m:=32) (z:=(-45208)) (w:=(-57694)) p16427x1_2 p16427x2_3
private theorem p16427x0_3 : Sum (page 16427) 0 96 (-46846) := join (a:=0) (n:=32) (m:=64) (z:=56056) (w:=(-102902)) p16427x0_1 p16427x1_3
private theorem p16427x3_4 : Sum (page 16427) 96 32 40928 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16427x4_5 : Sum (page 16427) 128 32 6044 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16427x5_6 : Sum (page 16427) 160 23 8588 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16427x4_6 : Sum (page 16427) 128 55 14632 := join (a:=128) (n:=32) (m:=23) (z:=6044) (w:=8588) p16427x4_5 p16427x5_6
private theorem p16427x3_6 : Sum (page 16427) 96 87 55560 := join (a:=96) (n:=32) (m:=55) (z:=40928) (w:=14632) p16427x3_4 p16427x4_6
private theorem p16427x0_6 : Sum (page 16427) 0 183 8714 := join (a:=0) (n:=96) (m:=87) (z:=(-46846)) (w:=55560) p16427x0_3 p16427x3_6
private theorem r16427 : Mixed 16427 16428 := rect_one (certify (K:=324) (blocks:=183) (s:=(-1261)) (t:=8714) (by decide +kernel) s16427x0_2 p16427x0_6 (by decide +kernel))
private theorem g16427 : Mixed 16428 16433 := from_sparse (skip_interval (n:=5) (w:=0x10018080e04) (by decide +kernel))
private theorem s16433x0_1 : Sum (candidate 16433) 1 192 (-2616) := checked (by decide +kernel)
private theorem s16433x1_2 : Sum (candidate 16433) 193 132 1173 := checked (by decide +kernel)
private theorem s16433x0_2 : Sum (candidate 16433) 1 324 (-1443) := join (a:=1) (n:=192) (m:=132) (z:=(-2616)) (w:=1173) s16433x0_1 s16433x1_2
private theorem p16433x0_1 : Sum (page 16433) 0 32 56000 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16433x1_2 : Sum (page 16433) 32 32 (-45134) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16433x2_3 : Sum (page 16433) 64 32 (-57627) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16433x1_3 : Sum (page 16433) 32 64 (-102761) := join (a:=32) (n:=32) (m:=32) (z:=(-45134)) (w:=(-57627)) p16433x1_2 p16433x2_3
private theorem p16433x0_3 : Sum (page 16433) 0 96 (-46761) := join (a:=0) (n:=32) (m:=64) (z:=56000) (w:=(-102761)) p16433x0_1 p16433x1_3
private theorem p16433x3_4 : Sum (page 16433) 96 32 40943 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16433x4_5 : Sum (page 16433) 128 32 6099 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16433x5_6 : Sum (page 16433) 160 23 8615 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16433x4_6 : Sum (page 16433) 128 55 14714 := join (a:=128) (n:=32) (m:=23) (z:=6099) (w:=8615) p16433x4_5 p16433x5_6
private theorem p16433x3_6 : Sum (page 16433) 96 87 55657 := join (a:=96) (n:=32) (m:=55) (z:=40943) (w:=14714) p16433x3_4 p16433x4_6
private theorem p16433x0_6 : Sum (page 16433) 0 183 8896 := join (a:=0) (n:=96) (m:=87) (z:=(-46761)) (w:=55657) p16433x0_3 p16433x3_6
private theorem r16433 : Mixed 16433 16434 := rect_one (certify (K:=324) (blocks:=183) (s:=(-1443)) (t:=8896) (by decide +kernel) s16433x0_2 p16433x0_6 (by decide +kernel))
private theorem g16433 : Mixed 16434 16447 := from_sparse (skip_interval (n:=13) (w:=0x202810a202148202202018100a02) (by decide +kernel))
private theorem s16447x0_1 : Sum (candidate 16447) 1 192 (-2458) := checked (by decide +kernel)
private theorem s16447x1_2 : Sum (candidate 16447) 193 132 1126 := checked (by decide +kernel)
private theorem s16447x0_2 : Sum (candidate 16447) 1 324 (-1332) := join (a:=1) (n:=192) (m:=132) (z:=(-2458)) (w:=1126) s16447x0_1 s16447x1_2
private theorem p16447x0_1 : Sum (page 16447) 0 32 55968 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16447x1_2 : Sum (page 16447) 32 32 (-45133) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16447x2_3 : Sum (page 16447) 64 32 (-57642) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16447x1_3 : Sum (page 16447) 32 64 (-102775) := join (a:=32) (n:=32) (m:=32) (z:=(-45133)) (w:=(-57642)) p16447x1_2 p16447x2_3
private theorem p16447x0_3 : Sum (page 16447) 0 96 (-46807) := join (a:=0) (n:=32) (m:=64) (z:=55968) (w:=(-102775)) p16447x0_1 p16447x1_3
private theorem p16447x3_4 : Sum (page 16447) 96 32 40892 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16447x4_5 : Sum (page 16447) 128 32 6082 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16447x5_6 : Sum (page 16447) 160 23 8618 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16447x4_6 : Sum (page 16447) 128 55 14700 := join (a:=128) (n:=32) (m:=23) (z:=6082) (w:=8618) p16447x4_5 p16447x5_6
private theorem p16447x3_6 : Sum (page 16447) 96 87 55592 := join (a:=96) (n:=32) (m:=55) (z:=40892) (w:=14700) p16447x3_4 p16447x4_6
private theorem p16447x0_6 : Sum (page 16447) 0 183 8785 := join (a:=0) (n:=96) (m:=87) (z:=(-46807)) (w:=55592) p16447x0_3 p16447x3_6
private theorem r16447 : Mixed 16447 16448 := rect_one (certify (K:=324) (blocks:=183) (s:=(-1332)) (t:=8785) (by decide +kernel) s16447x0_2 p16447x0_6 (by decide +kernel))
private theorem g16447 : Mixed 16448 16451 := from_sparse (skip_interval (n:=3) (w:=0x80640) (by decide +kernel))
private theorem s16451x0_1 : Sum (candidate 16451) 1 192 (-2438) := checked (by decide +kernel)
private theorem s16451x1_2 : Sum (candidate 16451) 193 132 1114 := checked (by decide +kernel)
private theorem s16451x0_2 : Sum (candidate 16451) 1 324 (-1324) := join (a:=1) (n:=192) (m:=132) (z:=(-2438)) (w:=1114) s16451x0_1 s16451x1_2
private theorem p16451x0_1 : Sum (page 16451) 0 32 55989 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16451x1_2 : Sum (page 16451) 32 32 (-45126) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16451x2_3 : Sum (page 16451) 64 32 (-57602) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16451x1_3 : Sum (page 16451) 32 64 (-102728) := join (a:=32) (n:=32) (m:=32) (z:=(-45126)) (w:=(-57602)) p16451x1_2 p16451x2_3
private theorem p16451x0_3 : Sum (page 16451) 0 96 (-46739) := join (a:=0) (n:=32) (m:=64) (z:=55989) (w:=(-102728)) p16451x0_1 p16451x1_3
private theorem p16451x3_4 : Sum (page 16451) 96 32 40844 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16451x4_5 : Sum (page 16451) 128 32 6060 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16451x5_6 : Sum (page 16451) 160 23 8612 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16451x4_6 : Sum (page 16451) 128 55 14672 := join (a:=128) (n:=32) (m:=23) (z:=6060) (w:=8612) p16451x4_5 p16451x5_6
private theorem p16451x3_6 : Sum (page 16451) 96 87 55516 := join (a:=96) (n:=32) (m:=55) (z:=40844) (w:=14672) p16451x3_4 p16451x4_6
private theorem p16451x0_6 : Sum (page 16451) 0 183 8777 := join (a:=0) (n:=96) (m:=87) (z:=(-46739)) (w:=55516) p16451x0_3 p16451x3_6
private theorem r16451 : Mixed 16451 16452 := rect_one (certify (K:=324) (blocks:=183) (s:=(-1324)) (t:=8777) (by decide +kernel) s16451x0_2 p16451x0_6 (by decide +kernel))
private theorem g16451 : Mixed 16452 16453 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem h0_1 : Mixed 15991 15992 := r15991
private theorem h1_2 : Mixed 15992 16001 := g15991
private theorem h2_3 : Mixed 16001 16002 := r16001
private theorem h1_3 : Mixed 15992 16002 := mixed_join (b:=16001) h1_2 h2_3
private theorem h0_3 : Mixed 15991 16002 := mixed_join (b:=15992) h0_1 h1_3
private theorem h3_4 : Mixed 16002 16007 := g16001
private theorem h4_5 : Mixed 16007 16008 := r16007
private theorem h5_6 : Mixed 16008 16033 := g16007
private theorem h4_6 : Mixed 16007 16033 := mixed_join (b:=16008) h4_5 h5_6
private theorem h3_6 : Mixed 16002 16033 := mixed_join (b:=16007) h3_4 h4_6
private theorem h0_6 : Mixed 15991 16033 := mixed_join (b:=16002) h0_3 h3_6
private theorem h6_7 : Mixed 16033 16034 := r16033
private theorem h7_8 : Mixed 16034 16057 := g16033
private theorem h8_9 : Mixed 16057 16058 := r16057
private theorem h7_9 : Mixed 16034 16058 := mixed_join (b:=16057) h7_8 h8_9
private theorem h6_9 : Mixed 16033 16058 := mixed_join (b:=16034) h6_7 h7_9
private theorem h9_10 : Mixed 16058 16061 := g16057
private theorem h10_11 : Mixed 16061 16062 := r16061
private theorem h11_12 : Mixed 16062 16063 := g16061
private theorem h10_12 : Mixed 16061 16063 := mixed_join (b:=16062) h10_11 h11_12
private theorem h9_12 : Mixed 16058 16063 := mixed_join (b:=16061) h9_10 h10_12
private theorem h6_12 : Mixed 16033 16063 := mixed_join (b:=16058) h6_9 h9_12
private theorem h0_12 : Mixed 15991 16063 := mixed_join (b:=16033) h0_6 h6_12
private theorem h12_13 : Mixed 16063 16064 := r16063
private theorem h13_14 : Mixed 16064 16067 := g16063
private theorem h14_15 : Mixed 16067 16068 := r16067
private theorem h13_15 : Mixed 16064 16068 := mixed_join (b:=16067) h13_14 h14_15
private theorem h12_15 : Mixed 16063 16068 := mixed_join (b:=16064) h12_13 h13_15
private theorem h15_16 : Mixed 16068 16069 := g16067
private theorem h16_17 : Mixed 16069 16070 := r16069
private theorem h17_18 : Mixed 16070 16073 := g16069
private theorem h16_18 : Mixed 16069 16073 := mixed_join (b:=16070) h16_17 h17_18
private theorem h15_18 : Mixed 16068 16073 := mixed_join (b:=16069) h15_16 h16_18
private theorem h12_18 : Mixed 16063 16073 := mixed_join (b:=16068) h12_15 h15_18
private theorem h18_19 : Mixed 16073 16074 := r16073
private theorem h19_20 : Mixed 16074 16087 := g16073
private theorem h20_21 : Mixed 16087 16088 := r16087
private theorem h19_21 : Mixed 16074 16088 := mixed_join (b:=16087) h19_20 h20_21
private theorem h18_21 : Mixed 16073 16088 := mixed_join (b:=16074) h18_19 h19_21
private theorem h21_22 : Mixed 16088 16091 := g16087
private theorem h22_23 : Mixed 16091 16092 := r16091
private theorem h23_24 : Mixed 16092 16097 := g16091
private theorem h22_24 : Mixed 16091 16097 := mixed_join (b:=16092) h22_23 h23_24
private theorem h21_24 : Mixed 16088 16097 := mixed_join (b:=16091) h21_22 h22_24
private theorem h18_24 : Mixed 16073 16097 := mixed_join (b:=16088) h18_21 h21_24
private theorem h12_24 : Mixed 16063 16097 := mixed_join (b:=16073) h12_18 h18_24
private theorem h0_24 : Mixed 15991 16097 := mixed_join (b:=16063) h0_12 h12_24
private theorem h24_25 : Mixed 16097 16098 := r16097
private theorem h25_26 : Mixed 16098 16103 := g16097
private theorem h26_27 : Mixed 16103 16104 := r16103
private theorem h25_27 : Mixed 16098 16104 := mixed_join (b:=16103) h25_26 h26_27
private theorem h24_27 : Mixed 16097 16104 := mixed_join (b:=16098) h24_25 h25_27
private theorem h27_28 : Mixed 16104 16111 := g16103
private theorem h28_29 : Mixed 16111 16112 := r16111
private theorem h29_30 : Mixed 16112 16127 := g16111
private theorem h28_30 : Mixed 16111 16127 := mixed_join (b:=16112) h28_29 h29_30
private theorem h27_30 : Mixed 16104 16127 := mixed_join (b:=16111) h27_28 h28_30
private theorem h24_30 : Mixed 16097 16127 := mixed_join (b:=16104) h24_27 h27_30
private theorem h30_31 : Mixed 16127 16128 := r16127
private theorem h31_32 : Mixed 16128 16129 := g16127
private theorem h32_33 : Mixed 16129 16130 := r16129
private theorem h31_33 : Mixed 16128 16130 := mixed_join (b:=16129) h31_32 h32_33
private theorem h30_33 : Mixed 16127 16130 := mixed_join (b:=16128) h30_31 h31_33
private theorem h33_34 : Mixed 16130 16139 := g16129
private theorem h34_35 : Mixed 16139 16140 := r16139
private theorem h35_36 : Mixed 16140 16141 := g16139
private theorem h34_36 : Mixed 16139 16141 := mixed_join (b:=16140) h34_35 h35_36
private theorem h33_36 : Mixed 16130 16141 := mixed_join (b:=16139) h33_34 h34_36
private theorem h30_36 : Mixed 16127 16141 := mixed_join (b:=16130) h30_33 h33_36
private theorem h24_36 : Mixed 16097 16141 := mixed_join (b:=16127) h24_30 h30_36
private theorem h36_37 : Mixed 16141 16142 := r16141
private theorem h37_38 : Mixed 16142 16183 := g16141
private theorem h38_39 : Mixed 16183 16184 := r16183
private theorem h37_39 : Mixed 16142 16184 := mixed_join (b:=16183) h37_38 h38_39
private theorem h36_39 : Mixed 16141 16184 := mixed_join (b:=16142) h36_37 h37_39
private theorem h39_40 : Mixed 16184 16187 := g16183
private theorem h40_41 : Mixed 16187 16188 := r16187
private theorem h41_42 : Mixed 16188 16189 := g16187
private theorem h40_42 : Mixed 16187 16189 := mixed_join (b:=16188) h40_41 h41_42
private theorem h39_42 : Mixed 16184 16189 := mixed_join (b:=16187) h39_40 h40_42
private theorem h36_42 : Mixed 16141 16189 := mixed_join (b:=16184) h36_39 h39_42
private theorem h42_43 : Mixed 16189 16190 := r16189
private theorem h43_44 : Mixed 16190 16193 := g16189
private theorem h44_45 : Mixed 16193 16194 := r16193
private theorem h43_45 : Mixed 16190 16194 := mixed_join (b:=16193) h43_44 h44_45
private theorem h42_45 : Mixed 16189 16194 := mixed_join (b:=16190) h42_43 h43_45
private theorem h45_46 : Mixed 16194 16217 := g16193
private theorem h46_47 : Mixed 16217 16218 := r16217
private theorem h47_48 : Mixed 16218 16223 := g16217
private theorem h46_48 : Mixed 16217 16223 := mixed_join (b:=16218) h46_47 h47_48
private theorem h45_48 : Mixed 16194 16223 := mixed_join (b:=16217) h45_46 h46_48
private theorem h42_48 : Mixed 16189 16223 := mixed_join (b:=16194) h42_45 h45_48
private theorem h36_48 : Mixed 16141 16223 := mixed_join (b:=16189) h36_42 h42_48
private theorem h24_48 : Mixed 16097 16223 := mixed_join (b:=16141) h24_36 h36_48
private theorem h0_48 : Mixed 15991 16223 := mixed_join (b:=16097) h0_24 h24_48
private theorem h48_49 : Mixed 16223 16224 := r16223
private theorem h49_50 : Mixed 16224 16229 := g16223
private theorem h50_51 : Mixed 16229 16230 := r16229
private theorem h49_51 : Mixed 16224 16230 := mixed_join (b:=16229) h49_50 h50_51
private theorem h48_51 : Mixed 16223 16230 := mixed_join (b:=16224) h48_49 h49_51
private theorem h51_52 : Mixed 16230 16231 := g16229
private theorem h52_53 : Mixed 16231 16232 := r16231
private theorem h53_54 : Mixed 16232 16249 := g16231
private theorem h52_54 : Mixed 16231 16249 := mixed_join (b:=16232) h52_53 h53_54
private theorem h51_54 : Mixed 16230 16249 := mixed_join (b:=16231) h51_52 h52_54
private theorem h48_54 : Mixed 16223 16249 := mixed_join (b:=16230) h48_51 h51_54
private theorem h54_55 : Mixed 16249 16250 := r16249
private theorem h55_56 : Mixed 16250 16253 := g16249
private theorem h56_57 : Mixed 16253 16254 := r16253
private theorem h55_57 : Mixed 16250 16254 := mixed_join (b:=16253) h55_56 h56_57
private theorem h54_57 : Mixed 16249 16254 := mixed_join (b:=16250) h54_55 h55_57
private theorem h57_58 : Mixed 16254 16267 := g16253
private theorem h58_59 : Mixed 16267 16268 := r16267
private theorem h59_60 : Mixed 16268 16273 := g16267
private theorem h58_60 : Mixed 16267 16273 := mixed_join (b:=16268) h58_59 h59_60
private theorem h57_60 : Mixed 16254 16273 := mixed_join (b:=16267) h57_58 h58_60
private theorem h54_60 : Mixed 16249 16273 := mixed_join (b:=16254) h54_57 h57_60
private theorem h48_60 : Mixed 16223 16273 := mixed_join (b:=16249) h48_54 h54_60
private theorem h60_61 : Mixed 16273 16274 := r16273
private theorem h61_62 : Mixed 16274 16301 := g16273
private theorem h62_63 : Mixed 16301 16302 := r16301
private theorem h61_63 : Mixed 16274 16302 := mixed_join (b:=16301) h61_62 h62_63
private theorem h60_63 : Mixed 16273 16302 := mixed_join (b:=16274) h60_61 h61_63
private theorem h63_64 : Mixed 16302 16319 := g16301
private theorem h64_65 : Mixed 16319 16320 := r16319
private theorem h65_66 : Mixed 16320 16333 := g16319
private theorem h64_66 : Mixed 16319 16333 := mixed_join (b:=16320) h64_65 h65_66
private theorem h63_66 : Mixed 16302 16333 := mixed_join (b:=16319) h63_64 h64_66
private theorem h60_66 : Mixed 16273 16333 := mixed_join (b:=16302) h60_63 h63_66
private theorem h66_67 : Mixed 16333 16334 := r16333
private theorem h67_68 : Mixed 16334 16339 := g16333
private theorem h68_69 : Mixed 16339 16340 := r16339
private theorem h67_69 : Mixed 16334 16340 := mixed_join (b:=16339) h67_68 h68_69
private theorem h66_69 : Mixed 16333 16340 := mixed_join (b:=16334) h66_67 h67_69
private theorem h69_70 : Mixed 16340 16349 := g16339
private theorem h70_71 : Mixed 16349 16350 := r16349
private theorem h71_72 : Mixed 16350 16361 := g16349
private theorem h70_72 : Mixed 16349 16361 := mixed_join (b:=16350) h70_71 h71_72
private theorem h69_72 : Mixed 16340 16361 := mixed_join (b:=16349) h69_70 h70_72
private theorem h66_72 : Mixed 16333 16361 := mixed_join (b:=16340) h66_69 h69_72
private theorem h60_72 : Mixed 16273 16361 := mixed_join (b:=16333) h60_66 h66_72
private theorem h48_72 : Mixed 16223 16361 := mixed_join (b:=16273) h48_60 h60_72
private theorem h72_73 : Mixed 16361 16362 := r16361
private theorem h73_74 : Mixed 16362 16363 := g16361
private theorem h74_75 : Mixed 16363 16364 := r16363
private theorem h73_75 : Mixed 16362 16364 := mixed_join (b:=16363) h73_74 h74_75
private theorem h72_75 : Mixed 16361 16364 := mixed_join (b:=16362) h72_73 h73_75
private theorem h75_76 : Mixed 16364 16369 := g16363
private theorem h76_77 : Mixed 16369 16370 := r16369
private theorem h77_78 : Mixed 16370 16381 := g16369
private theorem h76_78 : Mixed 16369 16381 := mixed_join (b:=16370) h76_77 h77_78
private theorem h75_78 : Mixed 16364 16381 := mixed_join (b:=16369) h75_76 h76_78
private theorem h72_78 : Mixed 16361 16381 := mixed_join (b:=16364) h72_75 h75_78
private theorem h78_79 : Mixed 16381 16382 := r16381
private theorem h79_80 : Mixed 16382 16384 := g16381
private theorem h80_81 : Mixed 16384 16385 := r16384
private theorem h79_81 : Mixed 16382 16385 := mixed_join (b:=16384) h79_80 h80_81
private theorem h78_81 : Mixed 16381 16385 := mixed_join (b:=16382) h78_79 h79_81
private theorem h81_82 : Mixed 16385 16411 := g16384
private theorem h82_83 : Mixed 16411 16412 := r16411
private theorem h83_84 : Mixed 16412 16417 := g16411
private theorem h82_84 : Mixed 16411 16417 := mixed_join (b:=16412) h82_83 h83_84
private theorem h81_84 : Mixed 16385 16417 := mixed_join (b:=16411) h81_82 h82_84
private theorem h78_84 : Mixed 16381 16417 := mixed_join (b:=16385) h78_81 h81_84
private theorem h72_84 : Mixed 16361 16417 := mixed_join (b:=16381) h72_78 h78_84
private theorem h84_85 : Mixed 16417 16418 := r16417
private theorem h85_86 : Mixed 16418 16421 := g16417
private theorem h86_87 : Mixed 16421 16422 := r16421
private theorem h85_87 : Mixed 16418 16422 := mixed_join (b:=16421) h85_86 h86_87
private theorem h84_87 : Mixed 16417 16422 := mixed_join (b:=16418) h84_85 h85_87
private theorem h87_88 : Mixed 16422 16427 := g16421
private theorem h88_89 : Mixed 16427 16428 := r16427
private theorem h89_90 : Mixed 16428 16433 := g16427
private theorem h88_90 : Mixed 16427 16433 := mixed_join (b:=16428) h88_89 h89_90
private theorem h87_90 : Mixed 16422 16433 := mixed_join (b:=16427) h87_88 h88_90
private theorem h84_90 : Mixed 16417 16433 := mixed_join (b:=16422) h84_87 h87_90
private theorem h90_91 : Mixed 16433 16434 := r16433
private theorem h91_92 : Mixed 16434 16447 := g16433
private theorem h92_93 : Mixed 16447 16448 := r16447
private theorem h91_93 : Mixed 16434 16448 := mixed_join (b:=16447) h91_92 h92_93
private theorem h90_93 : Mixed 16433 16448 := mixed_join (b:=16434) h90_91 h91_93
private theorem h93_94 : Mixed 16448 16451 := g16447
private theorem h94_95 : Mixed 16451 16452 := r16451
private theorem h95_96 : Mixed 16452 16453 := g16451
private theorem h94_96 : Mixed 16451 16453 := mixed_join (b:=16452) h94_95 h95_96
private theorem h93_96 : Mixed 16448 16453 := mixed_join (b:=16451) h93_94 h94_96
private theorem h90_96 : Mixed 16433 16453 := mixed_join (b:=16448) h90_93 h93_96
private theorem h84_96 : Mixed 16417 16453 := mixed_join (b:=16433) h84_90 h90_96
private theorem h72_96 : Mixed 16361 16453 := mixed_join (b:=16417) h72_84 h84_96
private theorem h48_96 : Mixed 16223 16453 := mixed_join (b:=16361) h48_72 h72_96
private theorem h0_96 : Mixed 15991 16453 := mixed_join (b:=16223) h0_48 h48_96
public theorem rows : Mixed 15991 16453 := h0_96
end ButheNumeric.Rect.RectGroup040
