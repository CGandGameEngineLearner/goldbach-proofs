module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup075
private theorem s32843x0_1 : Sum (candidate 32843) 1 192 614 := checked (by decide +kernel)
private theorem s32843x1_2 : Sum (candidate 32843) 193 36 (-2186) := checked (by decide +kernel)
private theorem s32843x0_2 : Sum (candidate 32843) 1 228 (-1572) := join (a:=1) (n:=192) (m:=36) (z:=614) (w:=(-2186)) s32843x0_1 s32843x1_2
private theorem p32843x0_1 : Sum (page 32843) 0 32 28038 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32843x1_2 : Sum (page 32843) 32 32 (-22578) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32843x0_2 : Sum (page 32843) 0 64 5460 := join (a:=0) (n:=32) (m:=32) (z:=28038) (w:=(-22578)) p32843x0_1 p32843x1_2
private theorem p32843x2_3 : Sum (page 32843) 64 32 (-28860) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32843x3_4 : Sum (page 32843) 96 32 20391 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32843x4_5 : Sum (page 32843) 128 2 (-5450) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32843x3_5 : Sum (page 32843) 96 34 14941 := join (a:=96) (n:=32) (m:=2) (z:=20391) (w:=(-5450)) p32843x3_4 p32843x4_5
private theorem p32843x2_5 : Sum (page 32843) 64 66 (-13919) := join (a:=64) (n:=32) (m:=34) (z:=(-28860)) (w:=14941) p32843x2_3 p32843x3_5
private theorem p32843x0_5 : Sum (page 32843) 0 130 (-8459) := join (a:=0) (n:=64) (m:=66) (z:=5460) (w:=(-13919)) p32843x0_2 p32843x2_5
private theorem r32843 : Mixed 32843 32844 := rect_one (certify (K:=228) (blocks:=130) (s:=(-1572)) (t:=(-8459)) (by decide +kernel) s32843x0_2 p32843x0_5 (by decide +kernel))
private theorem g32843 : Mixed 32844 32869 := from_sparse (skip_interval (n:=25) (w:=0x40b80806201d80822040d808160802808060403808d610018080a04) (by decide +kernel))
private theorem s32869x0_1 : Sum (candidate 32869) 1 192 489 := checked (by decide +kernel)
private theorem s32869x1_2 : Sum (candidate 32869) 193 36 (-2193) := checked (by decide +kernel)
private theorem s32869x0_2 : Sum (candidate 32869) 1 228 (-1704) := join (a:=1) (n:=192) (m:=36) (z:=489) (w:=(-2193)) s32869x0_1 s32869x1_2
private theorem p32869x0_1 : Sum (page 32869) 0 32 28013 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32869x1_2 : Sum (page 32869) 32 32 (-22574) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32869x0_2 : Sum (page 32869) 0 64 5439 := join (a:=0) (n:=32) (m:=32) (z:=28013) (w:=(-22574)) p32869x0_1 p32869x1_2
private theorem p32869x2_3 : Sum (page 32869) 64 32 (-28784) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32869x3_4 : Sum (page 32869) 96 32 20451 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32869x4_5 : Sum (page 32869) 128 2 (-5433) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32869x3_5 : Sum (page 32869) 96 34 15018 := join (a:=96) (n:=32) (m:=2) (z:=20451) (w:=(-5433)) p32869x3_4 p32869x4_5
private theorem p32869x2_5 : Sum (page 32869) 64 66 (-13766) := join (a:=64) (n:=32) (m:=34) (z:=(-28784)) (w:=15018) p32869x2_3 p32869x3_5
private theorem p32869x0_5 : Sum (page 32869) 0 130 (-8327) := join (a:=0) (n:=64) (m:=66) (z:=5439) (w:=(-13766)) p32869x0_2 p32869x2_5
private theorem r32869 : Mixed 32869 32870 := rect_one (certify (K:=228) (blocks:=130) (s:=(-1704)) (t:=(-8327)) (by decide +kernel) s32869x0_2 p32869x0_5 (by decide +kernel))
private theorem g32869 : Mixed 32870 32887 := from_sparse (skip_interval (n:=17) (w:=0x202810060241840620204810fa02238200602) (by decide +kernel))
private theorem s32887x0_1 : Sum (candidate 32887) 1 192 508 := checked (by decide +kernel)
private theorem s32887x1_2 : Sum (candidate 32887) 193 36 (-2171) := checked (by decide +kernel)
private theorem s32887x0_2 : Sum (candidate 32887) 1 228 (-1663) := join (a:=1) (n:=192) (m:=36) (z:=508) (w:=(-2171)) s32887x0_1 s32887x1_2
private theorem p32887x0_1 : Sum (page 32887) 0 32 27981 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32887x1_2 : Sum (page 32887) 32 32 (-22502) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32887x0_2 : Sum (page 32887) 0 64 5479 := join (a:=0) (n:=32) (m:=32) (z:=27981) (w:=(-22502)) p32887x0_1 p32887x1_2
private theorem p32887x2_3 : Sum (page 32887) 64 32 (-28839) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32887x3_4 : Sum (page 32887) 96 32 20431 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32887x4_5 : Sum (page 32887) 128 2 (-5439) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32887x3_5 : Sum (page 32887) 96 34 14992 := join (a:=96) (n:=32) (m:=2) (z:=20431) (w:=(-5439)) p32887x3_4 p32887x4_5
private theorem p32887x2_5 : Sum (page 32887) 64 66 (-13847) := join (a:=64) (n:=32) (m:=34) (z:=(-28839)) (w:=14992) p32887x2_3 p32887x3_5
private theorem p32887x0_5 : Sum (page 32887) 0 130 (-8368) := join (a:=0) (n:=64) (m:=66) (z:=5479) (w:=(-13847)) p32887x0_2 p32887x2_5
private theorem r32887 : Mixed 32887 32888 := rect_one (certify (K:=228) (blocks:=130) (s:=(-1663)) (t:=(-8368)) (by decide +kernel) s32887x0_2 p32887x0_5 (by decide +kernel))
private theorem g32887 : Mixed 32888 32909 := from_sparse (skip_interval (n:=21) (w:=0x4018080a08068080604538088680048080e040f8080608) (by decide +kernel))
private theorem s32909x0_1 : Sum (candidate 32909) 1 192 657 := checked (by decide +kernel)
private theorem s32909x1_2 : Sum (candidate 32909) 193 36 (-2300) := checked (by decide +kernel)
private theorem s32909x0_2 : Sum (candidate 32909) 1 228 (-1643) := join (a:=1) (n:=192) (m:=36) (z:=657) (w:=(-2300)) s32909x0_1 s32909x1_2
private theorem p32909x0_1 : Sum (page 32909) 0 32 28009 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32909x1_2 : Sum (page 32909) 32 32 (-22577) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32909x0_2 : Sum (page 32909) 0 64 5432 := join (a:=0) (n:=32) (m:=32) (z:=28009) (w:=(-22577)) p32909x0_1 p32909x1_2
private theorem p32909x2_3 : Sum (page 32909) 64 32 (-28801) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32909x3_4 : Sum (page 32909) 96 32 20414 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32909x4_5 : Sum (page 32909) 128 2 (-5433) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32909x3_5 : Sum (page 32909) 96 34 14981 := join (a:=96) (n:=32) (m:=2) (z:=20414) (w:=(-5433)) p32909x3_4 p32909x4_5
private theorem p32909x2_5 : Sum (page 32909) 64 66 (-13820) := join (a:=64) (n:=32) (m:=34) (z:=(-28801)) (w:=14981) p32909x2_3 p32909x3_5
private theorem p32909x0_5 : Sum (page 32909) 0 130 (-8388) := join (a:=0) (n:=64) (m:=66) (z:=5432) (w:=(-13820)) p32909x0_2 p32909x2_5
private theorem r32909 : Mixed 32909 32910 := rect_one (certify (K:=228) (blocks:=130) (s:=(-1643)) (t:=(-8388)) (by decide +kernel) s32909x0_2 p32909x0_5 (by decide +kernel))
private theorem g32909 : Mixed 32910 32911 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s32911x0_1 : Sum (candidate 32911) 1 192 640 := checked (by decide +kernel)
private theorem s32911x1_2 : Sum (candidate 32911) 193 36 (-2281) := checked (by decide +kernel)
private theorem s32911x0_2 : Sum (candidate 32911) 1 228 (-1641) := join (a:=1) (n:=192) (m:=36) (z:=640) (w:=(-2281)) s32911x0_1 s32911x1_2
private theorem p32911x0_1 : Sum (page 32911) 0 32 27971 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32911x1_2 : Sum (page 32911) 32 32 (-22606) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32911x0_2 : Sum (page 32911) 0 64 5365 := join (a:=0) (n:=32) (m:=32) (z:=27971) (w:=(-22606)) p32911x0_1 p32911x1_2
private theorem p32911x2_3 : Sum (page 32911) 64 32 (-28748) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32911x3_4 : Sum (page 32911) 96 32 20426 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32911x4_5 : Sum (page 32911) 128 2 (-5433) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32911x3_5 : Sum (page 32911) 96 34 14993 := join (a:=96) (n:=32) (m:=2) (z:=20426) (w:=(-5433)) p32911x3_4 p32911x4_5
private theorem p32911x2_5 : Sum (page 32911) 64 66 (-13755) := join (a:=64) (n:=32) (m:=34) (z:=(-28748)) (w:=14993) p32911x2_3 p32911x3_5
private theorem p32911x0_5 : Sum (page 32911) 0 130 (-8390) := join (a:=0) (n:=64) (m:=66) (z:=5365) (w:=(-13755)) p32911x0_2 p32911x2_5
private theorem r32911 : Mixed 32911 32912 := rect_one (certify (K:=228) (blocks:=130) (s:=(-1641)) (t:=(-8390)) (by decide +kernel) s32911x0_2 p32911x0_5 (by decide +kernel))
private theorem g32911 : Mixed 32912 32917 := from_sparse (skip_interval (n:=5) (w:=0x4028083610) (by decide +kernel))
private theorem s32917x0_1 : Sum (candidate 32917) 1 192 552 := checked (by decide +kernel)
private theorem s32917x1_2 : Sum (candidate 32917) 193 36 (-2187) := checked (by decide +kernel)
private theorem s32917x0_2 : Sum (candidate 32917) 1 228 (-1635) := join (a:=1) (n:=192) (m:=36) (z:=552) (w:=(-2187)) s32917x0_1 s32917x1_2
private theorem p32917x0_1 : Sum (page 32917) 0 32 27920 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32917x1_2 : Sum (page 32917) 32 32 (-22610) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32917x0_2 : Sum (page 32917) 0 64 5310 := join (a:=0) (n:=32) (m:=32) (z:=27920) (w:=(-22610)) p32917x0_1 p32917x1_2
private theorem p32917x2_3 : Sum (page 32917) 64 32 (-28760) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32917x3_4 : Sum (page 32917) 96 32 20485 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32917x4_5 : Sum (page 32917) 128 2 (-5431) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32917x3_5 : Sum (page 32917) 96 34 15054 := join (a:=96) (n:=32) (m:=2) (z:=20485) (w:=(-5431)) p32917x3_4 p32917x4_5
private theorem p32917x2_5 : Sum (page 32917) 64 66 (-13706) := join (a:=64) (n:=32) (m:=34) (z:=(-28760)) (w:=15054) p32917x2_3 p32917x3_5
private theorem p32917x0_5 : Sum (page 32917) 0 130 (-8396) := join (a:=0) (n:=64) (m:=66) (z:=5310) (w:=(-13706)) p32917x0_2 p32917x2_5
private theorem r32917 : Mixed 32917 32918 := rect_one (certify (K:=228) (blocks:=130) (s:=(-1635)) (t:=(-8396)) (by decide +kernel) s32917x0_2 p32917x0_5 (by decide +kernel))
private theorem g32917 : Mixed 32918 32933 := from_sparse (skip_interval (n:=15) (w:=0x101202068802602018101602038200602) (by decide +kernel))
private theorem s32933x0_1 : Sum (candidate 32933) 1 192 498 := checked (by decide +kernel)
private theorem s32933x1_2 : Sum (candidate 32933) 193 36 (-2255) := checked (by decide +kernel)
private theorem s32933x0_2 : Sum (candidate 32933) 1 228 (-1757) := join (a:=1) (n:=192) (m:=36) (z:=498) (w:=(-2255)) s32933x0_1 s32933x1_2
private theorem p32933x0_1 : Sum (page 32933) 0 32 27968 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32933x1_2 : Sum (page 32933) 32 32 (-22529) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32933x0_2 : Sum (page 32933) 0 64 5439 := join (a:=0) (n:=32) (m:=32) (z:=27968) (w:=(-22529)) p32933x0_1 p32933x1_2
private theorem p32933x2_3 : Sum (page 32933) 64 32 (-28740) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32933x3_4 : Sum (page 32933) 96 32 20442 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32933x4_5 : Sum (page 32933) 128 2 (-5415) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32933x3_5 : Sum (page 32933) 96 34 15027 := join (a:=96) (n:=32) (m:=2) (z:=20442) (w:=(-5415)) p32933x3_4 p32933x4_5
private theorem p32933x2_5 : Sum (page 32933) 64 66 (-13713) := join (a:=64) (n:=32) (m:=34) (z:=(-28740)) (w:=15027) p32933x2_3 p32933x3_5
private theorem p32933x0_5 : Sum (page 32933) 0 130 (-8274) := join (a:=0) (n:=64) (m:=66) (z:=5439) (w:=(-13713)) p32933x0_2 p32933x2_5
private theorem r32933 : Mixed 32933 32934 := rect_one (certify (K:=228) (blocks:=130) (s:=(-1757)) (t:=(-8274)) (by decide +kernel) s32933x0_2 p32933x0_5 (by decide +kernel))
private theorem g32933 : Mixed 32934 32939 := from_sparse (skip_interval (n:=5) (w:=0x2018200a02) (by decide +kernel))
private theorem s32939x0_1 : Sum (candidate 32939) 1 192 441 := checked (by decide +kernel)
private theorem s32939x1_2 : Sum (candidate 32939) 193 36 (-2207) := checked (by decide +kernel)
private theorem s32939x0_2 : Sum (candidate 32939) 1 228 (-1766) := join (a:=1) (n:=192) (m:=36) (z:=441) (w:=(-2207)) s32939x0_1 s32939x1_2
private theorem p32939x0_1 : Sum (page 32939) 0 32 28003 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32939x1_2 : Sum (page 32939) 32 32 (-22505) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32939x0_2 : Sum (page 32939) 0 64 5498 := join (a:=0) (n:=32) (m:=32) (z:=28003) (w:=(-22505)) p32939x0_1 p32939x1_2
private theorem p32939x2_3 : Sum (page 32939) 64 32 (-28734) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32939x3_4 : Sum (page 32939) 96 32 20381 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32939x4_5 : Sum (page 32939) 128 2 (-5410) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32939x3_5 : Sum (page 32939) 96 34 14971 := join (a:=96) (n:=32) (m:=2) (z:=20381) (w:=(-5410)) p32939x3_4 p32939x4_5
private theorem p32939x2_5 : Sum (page 32939) 64 66 (-13763) := join (a:=64) (n:=32) (m:=34) (z:=(-28734)) (w:=14971) p32939x2_3 p32939x3_5
private theorem p32939x0_5 : Sum (page 32939) 0 130 (-8265) := join (a:=0) (n:=64) (m:=66) (z:=5498) (w:=(-13763)) p32939x0_2 p32939x2_5
private theorem r32939 : Mixed 32939 32940 := rect_one (certify (K:=228) (blocks:=130) (s:=(-1766)) (t:=(-8265)) (by decide +kernel) s32939x0_2 p32939x0_5 (by decide +kernel))
private theorem g32939 : Mixed 32940 32941 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s32941x0_1 : Sum (candidate 32941) 1 192 419 := checked (by decide +kernel)
private theorem s32941x1_2 : Sum (candidate 32941) 193 36 (-2196) := checked (by decide +kernel)
private theorem s32941x0_2 : Sum (candidate 32941) 1 228 (-1777) := join (a:=1) (n:=192) (m:=36) (z:=419) (w:=(-2196)) s32941x0_1 s32941x1_2
private theorem p32941x0_1 : Sum (page 32941) 0 32 27944 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32941x1_2 : Sum (page 32941) 32 32 (-22444) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32941x0_2 : Sum (page 32941) 0 64 5500 := join (a:=0) (n:=32) (m:=32) (z:=27944) (w:=(-22444)) p32941x0_1 p32941x1_2
private theorem p32941x2_3 : Sum (page 32941) 64 32 (-28715) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32941x3_4 : Sum (page 32941) 96 32 20379 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32941x4_5 : Sum (page 32941) 128 2 (-5418) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32941x3_5 : Sum (page 32941) 96 34 14961 := join (a:=96) (n:=32) (m:=2) (z:=20379) (w:=(-5418)) p32941x3_4 p32941x4_5
private theorem p32941x2_5 : Sum (page 32941) 64 66 (-13754) := join (a:=64) (n:=32) (m:=34) (z:=(-28715)) (w:=14961) p32941x2_3 p32941x3_5
private theorem p32941x0_5 : Sum (page 32941) 0 130 (-8254) := join (a:=0) (n:=64) (m:=66) (z:=5500) (w:=(-13754)) p32941x0_2 p32941x2_5
private theorem r32941 : Mixed 32941 32942 := rect_one (certify (K:=228) (blocks:=130) (s:=(-1777)) (t:=(-8254)) (by decide +kernel) s32941x0_2 p32941x0_5 (by decide +kernel))
private theorem g32941 : Mixed 32942 32957 := from_sparse (skip_interval (n:=15) (w:=0x1006020f820a602048105e02028400602) (by decide +kernel))
private theorem s32957x0_1 : Sum (candidate 32957) 1 192 429 := checked (by decide +kernel)
private theorem s32957x1_2 : Sum (candidate 32957) 193 35 (-2123) := checked (by decide +kernel)
private theorem s32957x0_2 : Sum (candidate 32957) 1 227 (-1694) := join (a:=1) (n:=192) (m:=35) (z:=429) (w:=(-2123)) s32957x0_1 s32957x1_2
private theorem p32957x0_1 : Sum (page 32957) 0 32 27973 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32957x1_2 : Sum (page 32957) 32 32 (-22508) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32957x0_2 : Sum (page 32957) 0 64 5465 := join (a:=0) (n:=32) (m:=32) (z:=27973) (w:=(-22508)) p32957x0_1 p32957x1_2
private theorem p32957x2_3 : Sum (page 32957) 64 32 (-28729) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32957x3_4 : Sum (page 32957) 96 32 20390 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32957x4_5 : Sum (page 32957) 128 2 (-5419) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32957x3_5 : Sum (page 32957) 96 34 14971 := join (a:=96) (n:=32) (m:=2) (z:=20390) (w:=(-5419)) p32957x3_4 p32957x4_5
private theorem p32957x2_5 : Sum (page 32957) 64 66 (-13758) := join (a:=64) (n:=32) (m:=34) (z:=(-28729)) (w:=14971) p32957x2_3 p32957x3_5
private theorem p32957x0_5 : Sum (page 32957) 0 130 (-8293) := join (a:=0) (n:=64) (m:=66) (z:=5465) (w:=(-13758)) p32957x0_2 p32957x2_5
private theorem r32957 : Mixed 32957 32958 := rect_one (certify (K:=227) (blocks:=130) (s:=(-1694)) (t:=(-8293)) (by decide +kernel) s32957x0_2 p32957x0_5 (by decide +kernel))
private theorem g32957 : Mixed 32958 32969 := from_sparse (skip_interval (n:=11) (w:=0x20a202028100e02019002e02) (by decide +kernel))
private theorem s32969x0_1 : Sum (candidate 32969) 1 192 549 := checked (by decide +kernel)
private theorem s32969x1_2 : Sum (candidate 32969) 193 35 (-2106) := checked (by decide +kernel)
private theorem s32969x0_2 : Sum (candidate 32969) 1 227 (-1557) := join (a:=1) (n:=192) (m:=35) (z:=549) (w:=(-2106)) s32969x0_1 s32969x1_2
private theorem p32969x0_1 : Sum (page 32969) 0 32 27966 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32969x1_2 : Sum (page 32969) 32 32 (-22530) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32969x0_2 : Sum (page 32969) 0 64 5436 := join (a:=0) (n:=32) (m:=32) (z:=27966) (w:=(-22530)) p32969x0_1 p32969x1_2
private theorem p32969x2_3 : Sum (page 32969) 64 32 (-28761) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32969x3_4 : Sum (page 32969) 96 32 20319 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32969x4_5 : Sum (page 32969) 128 2 (-5424) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32969x3_5 : Sum (page 32969) 96 34 14895 := join (a:=96) (n:=32) (m:=2) (z:=20319) (w:=(-5424)) p32969x3_4 p32969x4_5
private theorem p32969x2_5 : Sum (page 32969) 64 66 (-13866) := join (a:=64) (n:=32) (m:=34) (z:=(-28761)) (w:=14895) p32969x2_3 p32969x3_5
private theorem p32969x0_5 : Sum (page 32969) 0 130 (-8430) := join (a:=0) (n:=64) (m:=66) (z:=5436) (w:=(-13866)) p32969x0_2 p32969x2_5
private theorem r32969 : Mixed 32969 32970 := rect_one (certify (K:=227) (blocks:=130) (s:=(-1557)) (t:=(-8430)) (by decide +kernel) s32969x0_2 p32969x0_5 (by decide +kernel))
private theorem g32969 : Mixed 32970 32971 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s32971x0_1 : Sum (candidate 32971) 1 192 567 := checked (by decide +kernel)
private theorem s32971x1_2 : Sum (candidate 32971) 193 35 (-2089) := checked (by decide +kernel)
private theorem s32971x0_2 : Sum (candidate 32971) 1 227 (-1522) := join (a:=1) (n:=192) (m:=35) (z:=567) (w:=(-2089)) s32971x0_1 s32971x1_2
private theorem p32971x0_1 : Sum (page 32971) 0 32 27942 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32971x1_2 : Sum (page 32971) 32 32 (-22582) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32971x0_2 : Sum (page 32971) 0 64 5360 := join (a:=0) (n:=32) (m:=32) (z:=27942) (w:=(-22582)) p32971x0_1 p32971x1_2
private theorem p32971x2_3 : Sum (page 32971) 64 32 (-28750) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32971x3_4 : Sum (page 32971) 96 32 20357 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32971x4_5 : Sum (page 32971) 128 2 (-5432) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32971x3_5 : Sum (page 32971) 96 34 14925 := join (a:=96) (n:=32) (m:=2) (z:=20357) (w:=(-5432)) p32971x3_4 p32971x4_5
private theorem p32971x2_5 : Sum (page 32971) 64 66 (-13825) := join (a:=64) (n:=32) (m:=34) (z:=(-28750)) (w:=14925) p32971x2_3 p32971x3_5
private theorem p32971x0_5 : Sum (page 32971) 0 130 (-8465) := join (a:=0) (n:=64) (m:=66) (z:=5360) (w:=(-13825)) p32971x0_2 p32971x2_5
private theorem r32971 : Mixed 32971 32972 := rect_one (certify (K:=227) (blocks:=130) (s:=(-1522)) (t:=(-8465)) (by decide +kernel) s32971x0_2 p32971x0_5 (by decide +kernel))
private theorem g32971 : Mixed 32972 32983 := from_sparse (skip_interval (n:=11) (w:=0x81a040180862100c8080604) (by decide +kernel))
private theorem s32983x0_1 : Sum (candidate 32983) 1 192 529 := checked (by decide +kernel)
private theorem s32983x1_2 : Sum (candidate 32983) 193 35 (-2069) := checked (by decide +kernel)
private theorem s32983x0_2 : Sum (candidate 32983) 1 227 (-1540) := join (a:=1) (n:=192) (m:=35) (z:=529) (w:=(-2069)) s32983x0_1 s32983x1_2
private theorem p32983x0_1 : Sum (page 32983) 0 32 27881 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32983x1_2 : Sum (page 32983) 32 32 (-22536) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32983x0_2 : Sum (page 32983) 0 64 5345 := join (a:=0) (n:=32) (m:=32) (z:=27881) (w:=(-22536)) p32983x0_1 p32983x1_2
private theorem p32983x2_3 : Sum (page 32983) 64 32 (-28703) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32983x3_4 : Sum (page 32983) 96 32 20342 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32983x4_5 : Sum (page 32983) 128 2 (-5431) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32983x3_5 : Sum (page 32983) 96 34 14911 := join (a:=96) (n:=32) (m:=2) (z:=20342) (w:=(-5431)) p32983x3_4 p32983x4_5
private theorem p32983x2_5 : Sum (page 32983) 64 66 (-13792) := join (a:=64) (n:=32) (m:=34) (z:=(-28703)) (w:=14911) p32983x2_3 p32983x3_5
private theorem p32983x0_5 : Sum (page 32983) 0 130 (-8447) := join (a:=0) (n:=64) (m:=66) (z:=5345) (w:=(-13792)) p32983x0_2 p32983x2_5
private theorem r32983 : Mixed 32983 32984 := rect_one (certify (K:=227) (blocks:=130) (s:=(-1540)) (t:=(-8447)) (by decide +kernel) s32983x0_2 p32983x0_5 (by decide +kernel))
private theorem g32983 : Mixed 32984 32987 := from_sparse (skip_interval (n:=3) (w:=0x81208) (by decide +kernel))
private theorem s32987x0_1 : Sum (candidate 32987) 1 192 540 := checked (by decide +kernel)
private theorem s32987x1_2 : Sum (candidate 32987) 193 35 (-2100) := checked (by decide +kernel)
private theorem s32987x0_2 : Sum (candidate 32987) 1 227 (-1560) := join (a:=1) (n:=192) (m:=35) (z:=540) (w:=(-2100)) s32987x0_1 s32987x1_2
private theorem p32987x0_1 : Sum (page 32987) 0 32 27930 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32987x1_2 : Sum (page 32987) 32 32 (-22577) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32987x0_2 : Sum (page 32987) 0 64 5353 := join (a:=0) (n:=32) (m:=32) (z:=27930) (w:=(-22577)) p32987x0_1 p32987x1_2
private theorem p32987x2_3 : Sum (page 32987) 64 32 (-28695) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32987x3_4 : Sum (page 32987) 96 32 20347 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32987x4_5 : Sum (page 32987) 128 2 (-5432) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32987x3_5 : Sum (page 32987) 96 34 14915 := join (a:=96) (n:=32) (m:=2) (z:=20347) (w:=(-5432)) p32987x3_4 p32987x4_5
private theorem p32987x2_5 : Sum (page 32987) 64 66 (-13780) := join (a:=64) (n:=32) (m:=34) (z:=(-28695)) (w:=14915) p32987x2_3 p32987x3_5
private theorem p32987x0_5 : Sum (page 32987) 0 130 (-8427) := join (a:=0) (n:=64) (m:=66) (z:=5353) (w:=(-13780)) p32987x0_2 p32987x2_5
private theorem r32987 : Mixed 32987 32988 := rect_one (certify (K:=227) (blocks:=130) (s:=(-1560)) (t:=(-8427)) (by decide +kernel) s32987x0_2 p32987x0_5 (by decide +kernel))
private theorem g32987 : Mixed 32988 32993 := from_sparse (skip_interval (n:=5) (w:=0x20018081604) (by decide +kernel))
private theorem s32993x0_1 : Sum (candidate 32993) 1 192 445 := checked (by decide +kernel)
private theorem s32993x1_2 : Sum (candidate 32993) 193 35 (-2095) := checked (by decide +kernel)
private theorem s32993x0_2 : Sum (candidate 32993) 1 227 (-1650) := join (a:=1) (n:=192) (m:=35) (z:=445) (w:=(-2095)) s32993x0_1 s32993x1_2
private theorem p32993x0_1 : Sum (page 32993) 0 32 27914 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32993x1_2 : Sum (page 32993) 32 32 (-22487) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32993x0_2 : Sum (page 32993) 0 64 5427 := join (a:=0) (n:=32) (m:=32) (z:=27914) (w:=(-22487)) p32993x0_1 p32993x1_2
private theorem p32993x2_3 : Sum (page 32993) 64 32 (-28708) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32993x3_4 : Sum (page 32993) 96 32 20371 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32993x4_5 : Sum (page 32993) 128 2 (-5427) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32993x3_5 : Sum (page 32993) 96 34 14944 := join (a:=96) (n:=32) (m:=2) (z:=20371) (w:=(-5427)) p32993x3_4 p32993x4_5
private theorem p32993x2_5 : Sum (page 32993) 64 66 (-13764) := join (a:=64) (n:=32) (m:=34) (z:=(-28708)) (w:=14944) p32993x2_3 p32993x3_5
private theorem p32993x0_5 : Sum (page 32993) 0 130 (-8337) := join (a:=0) (n:=64) (m:=66) (z:=5427) (w:=(-13764)) p32993x0_2 p32993x2_5
private theorem r32993 : Mixed 32993 32994 := rect_one (certify (K:=227) (blocks:=130) (s:=(-1650)) (t:=(-8337)) (by decide +kernel) s32993x0_2 p32993x0_5 (by decide +kernel))
private theorem g32993 : Mixed 32994 32999 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s32999x0_1 : Sum (candidate 32999) 1 192 486 := checked (by decide +kernel)
private theorem s32999x1_2 : Sum (candidate 32999) 193 37 (-2154) := checked (by decide +kernel)
private theorem s32999x0_2 : Sum (candidate 32999) 1 229 (-1668) := join (a:=1) (n:=192) (m:=37) (z:=486) (w:=(-2154)) s32999x0_1 s32999x1_2
private theorem p32999x0_1 : Sum (page 32999) 0 32 27986 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32999x1_2 : Sum (page 32999) 32 32 (-22493) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32999x0_2 : Sum (page 32999) 0 64 5493 := join (a:=0) (n:=32) (m:=32) (z:=27986) (w:=(-22493)) p32999x0_1 p32999x1_2
private theorem p32999x2_3 : Sum (page 32999) 64 32 (-28753) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32999x3_4 : Sum (page 32999) 96 32 20319 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32999x4_5 : Sum (page 32999) 128 1 6442 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32999x3_5 : Sum (page 32999) 96 33 26761 := join (a:=96) (n:=32) (m:=1) (z:=20319) (w:=6442) p32999x3_4 p32999x4_5
private theorem p32999x2_5 : Sum (page 32999) 64 65 (-1992) := join (a:=64) (n:=32) (m:=33) (z:=(-28753)) (w:=26761) p32999x2_3 p32999x3_5
private theorem p32999x0_5 : Sum (page 32999) 0 129 3501 := join (a:=0) (n:=64) (m:=65) (z:=5493) (w:=(-1992)) p32999x0_2 p32999x2_5
private theorem r32999 : Mixed 32999 33000 := rect_one (certify (K:=229) (blocks:=129) (s:=(-1668)) (t:=3501) (by decide +kernel) s32999x0_2 p32999x0_5 (by decide +kernel))
private theorem g32999 : Mixed 33000 33013 := from_sparse (skip_interval (n:=13) (w:=0x4058080610068080a04048087a08) (by decide +kernel))
private theorem s33013x0_1 : Sum (candidate 33013) 1 192 498 := checked (by decide +kernel)
private theorem s33013x1_2 : Sum (candidate 33013) 193 37 (-2167) := checked (by decide +kernel)
private theorem s33013x0_2 : Sum (candidate 33013) 1 229 (-1669) := join (a:=1) (n:=192) (m:=37) (z:=498) (w:=(-2167)) s33013x0_1 s33013x1_2
private theorem p33013x0_1 : Sum (page 33013) 0 32 27837 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33013x1_2 : Sum (page 33013) 32 32 (-22420) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33013x0_2 : Sum (page 33013) 0 64 5417 := join (a:=0) (n:=32) (m:=32) (z:=27837) (w:=(-22420)) p33013x0_1 p33013x1_2
private theorem p33013x2_3 : Sum (page 33013) 64 32 (-28682) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33013x3_4 : Sum (page 33013) 96 32 20331 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33013x4_5 : Sum (page 33013) 128 1 6436 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33013x3_5 : Sum (page 33013) 96 33 26767 := join (a:=96) (n:=32) (m:=1) (z:=20331) (w:=6436) p33013x3_4 p33013x4_5
private theorem p33013x2_5 : Sum (page 33013) 64 65 (-1915) := join (a:=64) (n:=32) (m:=33) (z:=(-28682)) (w:=26767) p33013x2_3 p33013x3_5
private theorem p33013x0_5 : Sum (page 33013) 0 129 3502 := join (a:=0) (n:=64) (m:=65) (z:=5417) (w:=(-1915)) p33013x0_2 p33013x2_5
private theorem r33013 : Mixed 33013 33014 := rect_one (certify (K:=229) (blocks:=129) (s:=(-1669)) (t:=3502) (by decide +kernel) s33013x0_2 p33013x0_5 (by decide +kernel))
private theorem g33013 : Mixed 33014 33023 := from_sparse (skip_interval (n:=9) (w:=0x20d8100e02448200602) (by decide +kernel))
private theorem s33023x0_1 : Sum (candidate 33023) 1 192 447 := checked (by decide +kernel)
private theorem s33023x1_2 : Sum (candidate 33023) 193 37 (-2157) := checked (by decide +kernel)
private theorem s33023x0_2 : Sum (candidate 33023) 1 229 (-1710) := join (a:=1) (n:=192) (m:=37) (z:=447) (w:=(-2157)) s33023x0_1 s33023x1_2
private theorem p33023x0_1 : Sum (page 33023) 0 32 27884 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33023x1_2 : Sum (page 33023) 32 32 (-22483) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33023x0_2 : Sum (page 33023) 0 64 5401 := join (a:=0) (n:=32) (m:=32) (z:=27884) (w:=(-22483)) p33023x0_1 p33023x1_2
private theorem p33023x2_3 : Sum (page 33023) 64 32 (-28639) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33023x3_4 : Sum (page 33023) 96 32 20349 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33023x4_5 : Sum (page 33023) 128 1 6432 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33023x3_5 : Sum (page 33023) 96 33 26781 := join (a:=96) (n:=32) (m:=1) (z:=20349) (w:=6432) p33023x3_4 p33023x4_5
private theorem p33023x2_5 : Sum (page 33023) 64 65 (-1858) := join (a:=64) (n:=32) (m:=33) (z:=(-28639)) (w:=26781) p33023x2_3 p33023x3_5
private theorem p33023x0_5 : Sum (page 33023) 0 129 3543 := join (a:=0) (n:=64) (m:=65) (z:=5401) (w:=(-1858)) p33023x0_2 p33023x2_5
private theorem r33023 : Mixed 33023 33024 := rect_one (certify (K:=229) (blocks:=129) (s:=(-1710)) (t:=3543) (by decide +kernel) s33023x0_2 p33023x0_5 (by decide +kernel))
private theorem g33023 : Mixed 33024 33029 := from_sparse (skip_interval (n:=5) (w:=0x4018083281) (by decide +kernel))
private theorem s33029x0_1 : Sum (candidate 33029) 1 192 443 := checked (by decide +kernel)
private theorem s33029x1_2 : Sum (candidate 33029) 193 37 (-2142) := checked (by decide +kernel)
private theorem s33029x0_2 : Sum (candidate 33029) 1 229 (-1699) := join (a:=1) (n:=192) (m:=37) (z:=443) (w:=(-2142)) s33029x0_1 s33029x1_2
private theorem p33029x0_1 : Sum (page 33029) 0 32 27912 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33029x1_2 : Sum (page 33029) 32 32 (-22485) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33029x0_2 : Sum (page 33029) 0 64 5427 := join (a:=0) (n:=32) (m:=32) (z:=27912) (w:=(-22485)) p33029x0_1 p33029x1_2
private theorem p33029x2_3 : Sum (page 33029) 64 32 (-28685) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33029x3_4 : Sum (page 33029) 96 32 20360 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33029x4_5 : Sum (page 33029) 128 1 6430 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33029x3_5 : Sum (page 33029) 96 33 26790 := join (a:=96) (n:=32) (m:=1) (z:=20360) (w:=6430) p33029x3_4 p33029x4_5
private theorem p33029x2_5 : Sum (page 33029) 64 65 (-1895) := join (a:=64) (n:=32) (m:=33) (z:=(-28685)) (w:=26790) p33029x2_3 p33029x3_5
private theorem p33029x0_5 : Sum (page 33029) 0 129 3532 := join (a:=0) (n:=64) (m:=65) (z:=5427) (w:=(-1895)) p33029x0_2 p33029x2_5
private theorem r33029 : Mixed 33029 33030 := rect_one (certify (K:=229) (blocks:=129) (s:=(-1699)) (t:=3532) (by decide +kernel) s33029x0_2 p33029x0_5 (by decide +kernel))
private theorem g33029 : Mixed 33030 33037 := from_sparse (skip_interval (n:=7) (w:=0x100a02018202202) (by decide +kernel))
private theorem s33037x0_1 : Sum (candidate 33037) 1 192 473 := checked (by decide +kernel)
private theorem s33037x1_2 : Sum (candidate 33037) 193 37 (-2156) := checked (by decide +kernel)
private theorem s33037x0_2 : Sum (candidate 33037) 1 229 (-1683) := join (a:=1) (n:=192) (m:=37) (z:=473) (w:=(-2156)) s33037x0_1 s33037x1_2
private theorem p33037x0_1 : Sum (page 33037) 0 32 27855 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33037x1_2 : Sum (page 33037) 32 32 (-22458) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33037x0_2 : Sum (page 33037) 0 64 5397 := join (a:=0) (n:=32) (m:=32) (z:=27855) (w:=(-22458)) p33037x0_1 p33037x1_2
private theorem p33037x2_3 : Sum (page 33037) 64 32 (-28681) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33037x3_4 : Sum (page 33037) 96 32 20366 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33037x4_5 : Sum (page 33037) 128 1 6434 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33037x3_5 : Sum (page 33037) 96 33 26800 := join (a:=96) (n:=32) (m:=1) (z:=20366) (w:=6434) p33037x3_4 p33037x4_5
private theorem p33037x2_5 : Sum (page 33037) 64 65 (-1881) := join (a:=64) (n:=32) (m:=33) (z:=(-28681)) (w:=26800) p33037x2_3 p33037x3_5
private theorem p33037x0_5 : Sum (page 33037) 0 129 3516 := join (a:=0) (n:=64) (m:=65) (z:=5397) (w:=(-1881)) p33037x0_2 p33037x2_5
private theorem r33037 : Mixed 33037 33038 := rect_one (certify (K:=229) (blocks:=129) (s:=(-1683)) (t:=3516) (by decide +kernel) s33037x0_2 p33037x0_5 (by decide +kernel))
private theorem g33037 : Mixed 33038 33049 := from_sparse (skip_interval (n:=11) (w:=0x200e02018115a02098401202) (by decide +kernel))
private theorem s33049x0_1 : Sum (candidate 33049) 1 192 525 := checked (by decide +kernel)
private theorem s33049x1_2 : Sum (candidate 33049) 193 37 (-2148) := checked (by decide +kernel)
private theorem s33049x0_2 : Sum (candidate 33049) 1 229 (-1623) := join (a:=1) (n:=192) (m:=37) (z:=525) (w:=(-2148)) s33049x0_1 s33049x1_2
private theorem p33049x0_1 : Sum (page 33049) 0 32 27866 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33049x1_2 : Sum (page 33049) 32 32 (-22484) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33049x0_2 : Sum (page 33049) 0 64 5382 := join (a:=0) (n:=32) (m:=32) (z:=27866) (w:=(-22484)) p33049x0_1 p33049x1_2
private theorem p33049x2_3 : Sum (page 33049) 64 32 (-28685) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33049x3_4 : Sum (page 33049) 96 32 20321 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33049x4_5 : Sum (page 33049) 128 1 6438 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33049x3_5 : Sum (page 33049) 96 33 26759 := join (a:=96) (n:=32) (m:=1) (z:=20321) (w:=6438) p33049x3_4 p33049x4_5
private theorem p33049x2_5 : Sum (page 33049) 64 65 (-1926) := join (a:=64) (n:=32) (m:=33) (z:=(-28685)) (w:=26759) p33049x2_3 p33049x3_5
private theorem p33049x0_5 : Sum (page 33049) 0 129 3456 := join (a:=0) (n:=64) (m:=65) (z:=5382) (w:=(-1926)) p33049x0_2 p33049x2_5
private theorem r33049 : Mixed 33049 33050 := rect_one (certify (K:=229) (blocks:=129) (s:=(-1623)) (t:=3456) (by decide +kernel) s33049x0_2 p33049x0_5 (by decide +kernel))
private theorem g33049 : Mixed 33050 33053 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s33053x0_1 : Sum (candidate 33053) 1 192 543 := checked (by decide +kernel)
private theorem s33053x1_2 : Sum (candidate 33053) 193 37 (-2187) := checked (by decide +kernel)
private theorem s33053x0_2 : Sum (candidate 33053) 1 229 (-1644) := join (a:=1) (n:=192) (m:=37) (z:=543) (w:=(-2187)) s33053x0_1 s33053x1_2
private theorem p33053x0_1 : Sum (page 33053) 0 32 27830 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33053x1_2 : Sum (page 33053) 32 32 (-22481) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33053x0_2 : Sum (page 33053) 0 64 5349 := join (a:=0) (n:=32) (m:=32) (z:=27830) (w:=(-22481)) p33053x0_1 p33053x1_2
private theorem p33053x2_3 : Sum (page 33053) 64 32 (-28665) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33053x3_4 : Sum (page 33053) 96 32 20356 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33053x4_5 : Sum (page 33053) 128 1 6437 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33053x3_5 : Sum (page 33053) 96 33 26793 := join (a:=96) (n:=32) (m:=1) (z:=20356) (w:=6437) p33053x3_4 p33053x4_5
private theorem p33053x2_5 : Sum (page 33053) 64 65 (-1872) := join (a:=64) (n:=32) (m:=33) (z:=(-28665)) (w:=26793) p33053x2_3 p33053x3_5
private theorem p33053x0_5 : Sum (page 33053) 0 129 3477 := join (a:=0) (n:=64) (m:=65) (z:=5349) (w:=(-1872)) p33053x0_2 p33053x2_5
private theorem r33053 : Mixed 33053 33054 := rect_one (certify (K:=229) (blocks:=129) (s:=(-1644)) (t:=3477) (by decide +kernel) s33053x0_2 p33053x0_5 (by decide +kernel))
private theorem g33053 : Mixed 33054 33071 := from_sparse (skip_interval (n:=17) (w:=0x2018105602028200602038101a02048800a02) (by decide +kernel))
private theorem s33071x0_1 : Sum (candidate 33071) 1 192 371 := checked (by decide +kernel)
private theorem s33071x1_2 : Sum (candidate 33071) 193 36 (-2198) := checked (by decide +kernel)
private theorem s33071x0_2 : Sum (candidate 33071) 1 228 (-1827) := join (a:=1) (n:=192) (m:=36) (z:=371) (w:=(-2198)) s33071x0_1 s33071x1_2
private theorem p33071x0_1 : Sum (page 33071) 0 32 27800 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33071x1_2 : Sum (page 33071) 32 32 (-22346) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33071x0_2 : Sum (page 33071) 0 64 5454 := join (a:=0) (n:=32) (m:=32) (z:=27800) (w:=(-22346)) p33071x0_1 p33071x1_2
private theorem p33071x2_3 : Sum (page 33071) 64 32 (-28619) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33071x3_4 : Sum (page 33071) 96 32 20383 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33071x4_5 : Sum (page 33071) 128 1 6434 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33071x3_5 : Sum (page 33071) 96 33 26817 := join (a:=96) (n:=32) (m:=1) (z:=20383) (w:=6434) p33071x3_4 p33071x4_5
private theorem p33071x2_5 : Sum (page 33071) 64 65 (-1802) := join (a:=64) (n:=32) (m:=33) (z:=(-28619)) (w:=26817) p33071x2_3 p33071x3_5
private theorem p33071x0_5 : Sum (page 33071) 0 129 3652 := join (a:=0) (n:=64) (m:=65) (z:=5454) (w:=(-1802)) p33071x0_2 p33071x2_5
private theorem r33071 : Mixed 33071 33072 := rect_one (certify (K:=228) (blocks:=129) (s:=(-1827)) (t:=3652) (by decide +kernel) s33071x0_2 p33071x0_5 (by decide +kernel))
private theorem g33071 : Mixed 33072 33073 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s33073x0_1 : Sum (candidate 33073) 1 192 378 := checked (by decide +kernel)
private theorem s33073x1_2 : Sum (candidate 33073) 193 36 (-2192) := checked (by decide +kernel)
private theorem s33073x0_2 : Sum (candidate 33073) 1 228 (-1814) := join (a:=1) (n:=192) (m:=36) (z:=378) (w:=(-2192)) s33073x0_1 s33073x1_2
private theorem p33073x0_1 : Sum (page 33073) 0 32 27781 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33073x1_2 : Sum (page 33073) 32 32 (-22324) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33073x0_2 : Sum (page 33073) 0 64 5457 := join (a:=0) (n:=32) (m:=32) (z:=27781) (w:=(-22324)) p33073x0_1 p33073x1_2
private theorem p33073x2_3 : Sum (page 33073) 64 32 (-28605) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33073x3_4 : Sum (page 33073) 96 32 20353 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33073x4_5 : Sum (page 33073) 128 1 6434 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33073x3_5 : Sum (page 33073) 96 33 26787 := join (a:=96) (n:=32) (m:=1) (z:=20353) (w:=6434) p33073x3_4 p33073x4_5
private theorem p33073x2_5 : Sum (page 33073) 64 65 (-1818) := join (a:=64) (n:=32) (m:=33) (z:=(-28605)) (w:=26787) p33073x2_3 p33073x3_5
private theorem p33073x0_5 : Sum (page 33073) 0 129 3639 := join (a:=0) (n:=64) (m:=65) (z:=5457) (w:=(-1818)) p33073x0_2 p33073x2_5
private theorem r33073 : Mixed 33073 33074 := rect_one (certify (K:=228) (blocks:=129) (s:=(-1814)) (t:=3639) (by decide +kernel) s33073x0_2 p33073x0_5 (by decide +kernel))
private theorem g33073 : Mixed 33074 33083 := from_sparse (skip_interval (n:=9) (w:=0x2018202602058103602) (by decide +kernel))
private theorem s33083x0_1 : Sum (candidate 33083) 1 192 420 := checked (by decide +kernel)
private theorem s33083x1_2 : Sum (candidate 33083) 193 36 (-2142) := checked (by decide +kernel)
private theorem s33083x0_2 : Sum (candidate 33083) 1 228 (-1722) := join (a:=1) (n:=192) (m:=36) (z:=420) (w:=(-2142)) s33083x0_1 s33083x1_2
private theorem p33083x0_1 : Sum (page 33083) 0 32 27873 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33083x1_2 : Sum (page 33083) 32 32 (-22420) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33083x0_2 : Sum (page 33083) 0 64 5453 := join (a:=0) (n:=32) (m:=32) (z:=27873) (w:=(-22420)) p33083x0_1 p33083x1_2
private theorem p33083x2_3 : Sum (page 33083) 64 32 (-28659) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33083x3_4 : Sum (page 33083) 96 32 20313 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33083x4_5 : Sum (page 33083) 128 1 6440 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33083x3_5 : Sum (page 33083) 96 33 26753 := join (a:=96) (n:=32) (m:=1) (z:=20313) (w:=6440) p33083x3_4 p33083x4_5
private theorem p33083x2_5 : Sum (page 33083) 64 65 (-1906) := join (a:=64) (n:=32) (m:=33) (z:=(-28659)) (w:=26753) p33083x2_3 p33083x3_5
private theorem p33083x0_5 : Sum (page 33083) 0 129 3547 := join (a:=0) (n:=64) (m:=65) (z:=5453) (w:=(-1906)) p33083x0_2 p33083x2_5
private theorem r33083 : Mixed 33083 33084 := rect_one (certify (K:=228) (blocks:=129) (s:=(-1722)) (t:=3547) (by decide +kernel) s33083x0_2 p33083x0_5 (by decide +kernel))
private theorem g33083 : Mixed 33084 33091 := from_sparse (skip_interval (n:=7) (w:=0x80e40018080a04) (by decide +kernel))
private theorem s33091x0_1 : Sum (candidate 33091) 1 192 506 := checked (by decide +kernel)
private theorem s33091x1_2 : Sum (candidate 33091) 193 36 (-2157) := checked (by decide +kernel)
private theorem s33091x0_2 : Sum (candidate 33091) 1 228 (-1651) := join (a:=1) (n:=192) (m:=36) (z:=506) (w:=(-2157)) s33091x0_1 s33091x1_2
private theorem p33091x0_1 : Sum (page 33091) 0 32 27826 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33091x1_2 : Sum (page 33091) 32 32 (-22410) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33091x0_2 : Sum (page 33091) 0 64 5416 := join (a:=0) (n:=32) (m:=32) (z:=27826) (w:=(-22410)) p33091x0_1 p33091x1_2
private theorem p33091x2_3 : Sum (page 33091) 64 32 (-28643) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33091x3_4 : Sum (page 33091) 96 32 20276 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33091x4_5 : Sum (page 33091) 128 1 6427 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33091x3_5 : Sum (page 33091) 96 33 26703 := join (a:=96) (n:=32) (m:=1) (z:=20276) (w:=6427) p33091x3_4 p33091x4_5
private theorem p33091x2_5 : Sum (page 33091) 64 65 (-1940) := join (a:=64) (n:=32) (m:=33) (z:=(-28643)) (w:=26703) p33091x2_3 p33091x3_5
private theorem p33091x0_5 : Sum (page 33091) 0 129 3476 := join (a:=0) (n:=64) (m:=65) (z:=5416) (w:=(-1940)) p33091x0_2 p33091x2_5
private theorem r33091 : Mixed 33091 33092 := rect_one (certify (K:=228) (blocks:=129) (s:=(-1651)) (t:=3476) (by decide +kernel) s33091x0_2 p33091x0_5 (by decide +kernel))
private theorem g33091 : Mixed 33092 33107 := from_sparse (skip_interval (n:=15) (w:=0x80610038089e04018082e08028081204) (by decide +kernel))
private theorem s33107x0_1 : Sum (candidate 33107) 1 192 444 := checked (by decide +kernel)
private theorem s33107x1_2 : Sum (candidate 33107) 193 36 (-2134) := checked (by decide +kernel)
private theorem s33107x0_2 : Sum (candidate 33107) 1 228 (-1690) := join (a:=1) (n:=192) (m:=36) (z:=444) (w:=(-2134)) s33107x0_1 s33107x1_2
private theorem p33107x0_1 : Sum (page 33107) 0 32 27821 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33107x1_2 : Sum (page 33107) 32 32 (-22407) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33107x0_2 : Sum (page 33107) 0 64 5414 := join (a:=0) (n:=32) (m:=32) (z:=27821) (w:=(-22407)) p33107x0_1 p33107x1_2
private theorem p33107x2_3 : Sum (page 33107) 64 32 (-28627) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33107x3_4 : Sum (page 33107) 96 32 20309 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33107x4_5 : Sum (page 33107) 128 1 6419 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33107x3_5 : Sum (page 33107) 96 33 26728 := join (a:=96) (n:=32) (m:=1) (z:=20309) (w:=6419) p33107x3_4 p33107x4_5
private theorem p33107x2_5 : Sum (page 33107) 64 65 (-1899) := join (a:=64) (n:=32) (m:=33) (z:=(-28627)) (w:=26728) p33107x2_3 p33107x3_5
private theorem p33107x0_5 : Sum (page 33107) 0 129 3515 := join (a:=0) (n:=64) (m:=65) (z:=5414) (w:=(-1899)) p33107x0_2 p33107x2_5
private theorem r33107 : Mixed 33107 33108 := rect_one (certify (K:=228) (blocks:=129) (s:=(-1690)) (t:=3515) (by decide +kernel) s33107x0_2 p33107x0_5 (by decide +kernel))
private theorem g33107 : Mixed 33108 33113 := from_sparse (skip_interval (n:=5) (w:=0x804808e204) (by decide +kernel))
private theorem s33113x0_1 : Sum (candidate 33113) 1 192 453 := checked (by decide +kernel)
private theorem s33113x1_2 : Sum (candidate 33113) 193 36 (-2116) := checked (by decide +kernel)
private theorem s33113x0_2 : Sum (candidate 33113) 1 228 (-1663) := join (a:=1) (n:=192) (m:=36) (z:=453) (w:=(-2116)) s33113x0_1 s33113x1_2
private theorem p33113x0_1 : Sum (page 33113) 0 32 27807 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33113x1_2 : Sum (page 33113) 32 32 (-22396) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33113x0_2 : Sum (page 33113) 0 64 5411 := join (a:=0) (n:=32) (m:=32) (z:=27807) (w:=(-22396)) p33113x0_1 p33113x1_2
private theorem p33113x2_3 : Sum (page 33113) 64 32 (-28640) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33113x3_4 : Sum (page 33113) 96 32 20298 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33113x4_5 : Sum (page 33113) 128 1 6419 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33113x3_5 : Sum (page 33113) 96 33 26717 := join (a:=96) (n:=32) (m:=1) (z:=20298) (w:=6419) p33113x3_4 p33113x4_5
private theorem p33113x2_5 : Sum (page 33113) 64 65 (-1923) := join (a:=64) (n:=32) (m:=33) (z:=(-28640)) (w:=26717) p33113x2_3 p33113x3_5
private theorem p33113x0_5 : Sum (page 33113) 0 129 3488 := join (a:=0) (n:=64) (m:=65) (z:=5411) (w:=(-1923)) p33113x0_2 p33113x2_5
private theorem r33113 : Mixed 33113 33114 := rect_one (certify (K:=228) (blocks:=129) (s:=(-1663)) (t:=3488) (by decide +kernel) s33113x0_2 p33113x0_5 (by decide +kernel))
private theorem g33113 : Mixed 33114 33119 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s33119x0_1 : Sum (candidate 33119) 1 192 530 := checked (by decide +kernel)
private theorem s33119x1_2 : Sum (candidate 33119) 193 36 (-2090) := checked (by decide +kernel)
private theorem s33119x0_2 : Sum (candidate 33119) 1 228 (-1560) := join (a:=1) (n:=192) (m:=36) (z:=530) (w:=(-2090)) s33119x0_1 s33119x1_2
private theorem p33119x0_1 : Sum (page 33119) 0 32 27768 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33119x1_2 : Sum (page 33119) 32 32 (-22376) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33119x0_2 : Sum (page 33119) 0 64 5392 := join (a:=0) (n:=32) (m:=32) (z:=27768) (w:=(-22376)) p33119x0_1 p33119x1_2
private theorem p33119x2_3 : Sum (page 33119) 64 32 (-28644) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33119x3_4 : Sum (page 33119) 96 32 20226 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33119x4_5 : Sum (page 33119) 128 1 6411 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33119x3_5 : Sum (page 33119) 96 33 26637 := join (a:=96) (n:=32) (m:=1) (z:=20226) (w:=6411) p33119x3_4 p33119x4_5
private theorem p33119x2_5 : Sum (page 33119) 64 65 (-2007) := join (a:=64) (n:=32) (m:=33) (z:=(-28644)) (w:=26637) p33119x2_3 p33119x3_5
private theorem p33119x0_5 : Sum (page 33119) 0 129 3385 := join (a:=0) (n:=64) (m:=65) (z:=5392) (w:=(-2007)) p33119x0_2 p33119x2_5
private theorem r33119 : Mixed 33119 33120 := rect_one (certify (K:=228) (blocks:=129) (s:=(-1560)) (t:=3385) (by decide +kernel) s33119x0_2 p33119x0_5 (by decide +kernel))
private theorem g33119 : Mixed 33120 33149 := from_sparse (skip_interval (n:=29) (w:=0x4048080a080580806040f8081a1001808220403808a2084e8086a04018081620) (by decide +kernel))
private theorem s33149x0_1 : Sum (candidate 33149) 1 192 411 := checked (by decide +kernel)
private theorem s33149x1_2 : Sum (candidate 33149) 193 36 (-2063) := checked (by decide +kernel)
private theorem s33149x0_2 : Sum (candidate 33149) 1 228 (-1652) := join (a:=1) (n:=192) (m:=36) (z:=411) (w:=(-2063)) s33149x0_1 s33149x1_2
private theorem p33149x0_1 : Sum (page 33149) 0 32 27746 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33149x1_2 : Sum (page 33149) 32 32 (-22413) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33149x0_2 : Sum (page 33149) 0 64 5333 := join (a:=0) (n:=32) (m:=32) (z:=27746) (w:=(-22413)) p33149x0_1 p33149x1_2
private theorem p33149x2_3 : Sum (page 33149) 64 32 (-28515) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33149x3_4 : Sum (page 33149) 96 32 20251 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33149x4_5 : Sum (page 33149) 128 1 6408 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33149x3_5 : Sum (page 33149) 96 33 26659 := join (a:=96) (n:=32) (m:=1) (z:=20251) (w:=6408) p33149x3_4 p33149x4_5
private theorem p33149x2_5 : Sum (page 33149) 64 65 (-1856) := join (a:=64) (n:=32) (m:=33) (z:=(-28515)) (w:=26659) p33149x2_3 p33149x3_5
private theorem p33149x0_5 : Sum (page 33149) 0 129 3477 := join (a:=0) (n:=64) (m:=65) (z:=5333) (w:=(-1856)) p33149x0_2 p33149x2_5
private theorem r33149 : Mixed 33149 33150 := rect_one (certify (K:=228) (blocks:=129) (s:=(-1652)) (t:=3477) (by decide +kernel) s33149x0_2 p33149x0_5 (by decide +kernel))
private theorem g33149 : Mixed 33150 33151 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s33151x0_1 : Sum (candidate 33151) 1 192 410 := checked (by decide +kernel)
private theorem s33151x1_2 : Sum (candidate 33151) 193 36 (-2041) := checked (by decide +kernel)
private theorem s33151x0_2 : Sum (candidate 33151) 1 228 (-1631) := join (a:=1) (n:=192) (m:=36) (z:=410) (w:=(-2041)) s33151x0_1 s33151x1_2
private theorem p33151x0_1 : Sum (page 33151) 0 32 27747 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33151x1_2 : Sum (page 33151) 32 32 (-22403) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33151x0_2 : Sum (page 33151) 0 64 5344 := join (a:=0) (n:=32) (m:=32) (z:=27747) (w:=(-22403)) p33151x0_1 p33151x1_2
private theorem p33151x2_3 : Sum (page 33151) 64 32 (-28534) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33151x3_4 : Sum (page 33151) 96 32 20237 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33151x4_5 : Sum (page 33151) 128 1 6409 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33151x3_5 : Sum (page 33151) 96 33 26646 := join (a:=96) (n:=32) (m:=1) (z:=20237) (w:=6409) p33151x3_4 p33151x4_5
private theorem p33151x2_5 : Sum (page 33151) 64 65 (-1888) := join (a:=64) (n:=32) (m:=33) (z:=(-28534)) (w:=26646) p33151x2_3 p33151x3_5
private theorem p33151x0_5 : Sum (page 33151) 0 129 3456 := join (a:=0) (n:=64) (m:=65) (z:=5344) (w:=(-1888)) p33151x0_2 p33151x2_5
private theorem r33151 : Mixed 33151 33152 := rect_one (certify (K:=228) (blocks:=129) (s:=(-1631)) (t:=3456) (by decide +kernel) s33151x0_2 p33151x0_5 (by decide +kernel))
private theorem g33151 : Mixed 33152 33161 := from_sparse (skip_interval (n:=9) (w:=0x8018088e04028080680) (by decide +kernel))
private theorem s33161x0_1 : Sum (candidate 33161) 1 192 381 := checked (by decide +kernel)
private theorem s33161x1_2 : Sum (candidate 33161) 193 36 (-2086) := checked (by decide +kernel)
private theorem s33161x0_2 : Sum (candidate 33161) 1 228 (-1705) := join (a:=1) (n:=192) (m:=36) (z:=381) (w:=(-2086)) s33161x0_1 s33161x1_2
private theorem p33161x0_1 : Sum (page 33161) 0 32 27797 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33161x1_2 : Sum (page 33161) 32 32 (-22344) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33161x0_2 : Sum (page 33161) 0 64 5453 := join (a:=0) (n:=32) (m:=32) (z:=27797) (w:=(-22344)) p33161x0_1 p33161x1_2
private theorem p33161x2_3 : Sum (page 33161) 64 32 (-28563) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33161x3_4 : Sum (page 33161) 96 32 20232 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33161x4_5 : Sum (page 33161) 128 1 6408 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33161x3_5 : Sum (page 33161) 96 33 26640 := join (a:=96) (n:=32) (m:=1) (z:=20232) (w:=6408) p33161x3_4 p33161x4_5
private theorem p33161x2_5 : Sum (page 33161) 64 65 (-1923) := join (a:=64) (n:=32) (m:=33) (z:=(-28563)) (w:=26640) p33161x2_3 p33161x3_5
private theorem p33161x0_5 : Sum (page 33161) 0 129 3530 := join (a:=0) (n:=64) (m:=65) (z:=5453) (w:=(-1923)) p33161x0_2 p33161x2_5
private theorem r33161 : Mixed 33161 33162 := rect_one (certify (K:=228) (blocks:=129) (s:=(-1705)) (t:=3530) (by decide +kernel) s33161x0_2 p33161x0_5 (by decide +kernel))
private theorem g33161 : Mixed 33162 33179 := from_sparse (skip_interval (n:=17) (w:=0x2018203202188100602148402202048101a02) (by decide +kernel))
private theorem s33179x0_1 : Sum (candidate 33179) 1 192 369 := checked (by decide +kernel)
private theorem s33179x1_2 : Sum (candidate 33179) 193 36 (-2111) := checked (by decide +kernel)
private theorem s33179x0_2 : Sum (candidate 33179) 1 228 (-1742) := join (a:=1) (n:=192) (m:=36) (z:=369) (w:=(-2111)) s33179x0_1 s33179x1_2
private theorem p33179x0_1 : Sum (page 33179) 0 32 27679 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33179x1_2 : Sum (page 33179) 32 32 (-22335) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33179x0_2 : Sum (page 33179) 0 64 5344 := join (a:=0) (n:=32) (m:=32) (z:=27679) (w:=(-22335)) p33179x0_1 p33179x1_2
private theorem p33179x2_3 : Sum (page 33179) 64 32 (-28499) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33179x3_4 : Sum (page 33179) 96 32 20318 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33179x4_5 : Sum (page 33179) 128 1 6404 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33179x3_5 : Sum (page 33179) 96 33 26722 := join (a:=96) (n:=32) (m:=1) (z:=20318) (w:=6404) p33179x3_4 p33179x4_5
private theorem p33179x2_5 : Sum (page 33179) 64 65 (-1777) := join (a:=64) (n:=32) (m:=33) (z:=(-28499)) (w:=26722) p33179x2_3 p33179x3_5
private theorem p33179x0_5 : Sum (page 33179) 0 129 3567 := join (a:=0) (n:=64) (m:=65) (z:=5344) (w:=(-1777)) p33179x0_2 p33179x2_5
private theorem r33179 : Mixed 33179 33180 := rect_one (certify (K:=228) (blocks:=129) (s:=(-1742)) (t:=3567) (by decide +kernel) s33179x0_2 p33179x0_5 (by decide +kernel))
private theorem g33179 : Mixed 33180 33181 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s33181x0_1 : Sum (candidate 33181) 1 192 346 := checked (by decide +kernel)
private theorem s33181x1_2 : Sum (candidate 33181) 193 36 (-2098) := checked (by decide +kernel)
private theorem s33181x0_2 : Sum (candidate 33181) 1 228 (-1752) := join (a:=1) (n:=192) (m:=36) (z:=346) (w:=(-2098)) s33181x0_1 s33181x1_2
private theorem p33181x0_1 : Sum (page 33181) 0 32 27694 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33181x1_2 : Sum (page 33181) 32 32 (-22319) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33181x0_2 : Sum (page 33181) 0 64 5375 := join (a:=0) (n:=32) (m:=32) (z:=27694) (w:=(-22319)) p33181x0_1 p33181x1_2
private theorem p33181x2_3 : Sum (page 33181) 64 32 (-28513) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33181x3_4 : Sum (page 33181) 96 32 20308 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33181x4_5 : Sum (page 33181) 128 1 6407 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33181x3_5 : Sum (page 33181) 96 33 26715 := join (a:=96) (n:=32) (m:=1) (z:=20308) (w:=6407) p33181x3_4 p33181x4_5
private theorem p33181x2_5 : Sum (page 33181) 64 65 (-1798) := join (a:=64) (n:=32) (m:=33) (z:=(-28513)) (w:=26715) p33181x2_3 p33181x3_5
private theorem p33181x0_5 : Sum (page 33181) 0 129 3577 := join (a:=0) (n:=64) (m:=65) (z:=5375) (w:=(-1798)) p33181x0_2 p33181x2_5
private theorem r33181 : Mixed 33181 33182 := rect_one (certify (K:=228) (blocks:=129) (s:=(-1752)) (t:=3577) (by decide +kernel) s33181x0_2 p33181x0_5 (by decide +kernel))
private theorem g33181 : Mixed 33182 33191 := from_sparse (skip_interval (n:=9) (w:=0x2018100e02028803602) (by decide +kernel))
private theorem s33191x0_1 : Sum (candidate 33191) 1 192 467 := checked (by decide +kernel)
private theorem s33191x1_2 : Sum (candidate 33191) 193 36 (-2088) := checked (by decide +kernel)
private theorem s33191x0_2 : Sum (candidate 33191) 1 228 (-1621) := join (a:=1) (n:=192) (m:=36) (z:=467) (w:=(-2088)) s33191x0_1 s33191x1_2
private theorem p33191x0_1 : Sum (page 33191) 0 32 27759 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33191x1_2 : Sum (page 33191) 32 32 (-22445) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33191x0_2 : Sum (page 33191) 0 64 5314 := join (a:=0) (n:=32) (m:=32) (z:=27759) (w:=(-22445)) p33191x0_1 p33191x1_2
private theorem p33191x2_3 : Sum (page 33191) 64 32 (-28596) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33191x3_4 : Sum (page 33191) 96 32 20320 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33191x4_5 : Sum (page 33191) 128 1 6408 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33191x3_5 : Sum (page 33191) 96 33 26728 := join (a:=96) (n:=32) (m:=1) (z:=20320) (w:=6408) p33191x3_4 p33191x4_5
private theorem p33191x2_5 : Sum (page 33191) 64 65 (-1868) := join (a:=64) (n:=32) (m:=33) (z:=(-28596)) (w:=26728) p33191x2_3 p33191x3_5
private theorem p33191x0_5 : Sum (page 33191) 0 129 3446 := join (a:=0) (n:=64) (m:=65) (z:=5314) (w:=(-1868)) p33191x0_2 p33191x2_5
private theorem r33191 : Mixed 33191 33192 := rect_one (certify (K:=228) (blocks:=129) (s:=(-1621)) (t:=3446) (by decide +kernel) s33191x0_2 p33191x0_5 (by decide +kernel))
private theorem g33191 : Mixed 33192 33199 := from_sparse (skip_interval (n:=7) (w:=0x8b204018082608) (by decide +kernel))
private theorem s33199x0_1 : Sum (candidate 33199) 1 192 461 := checked (by decide +kernel)
private theorem s33199x1_2 : Sum (candidate 33199) 193 36 (-2097) := checked (by decide +kernel)
private theorem s33199x0_2 : Sum (candidate 33199) 1 228 (-1636) := join (a:=1) (n:=192) (m:=36) (z:=461) (w:=(-2097)) s33199x0_1 s33199x1_2
private theorem p33199x0_1 : Sum (page 33199) 0 32 27730 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33199x1_2 : Sum (page 33199) 32 32 (-22393) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33199x0_2 : Sum (page 33199) 0 64 5337 := join (a:=0) (n:=32) (m:=32) (z:=27730) (w:=(-22393)) p33199x0_1 p33199x1_2
private theorem p33199x2_3 : Sum (page 33199) 64 32 (-28548) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33199x3_4 : Sum (page 33199) 96 32 20265 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33199x4_5 : Sum (page 33199) 128 1 6407 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33199x3_5 : Sum (page 33199) 96 33 26672 := join (a:=96) (n:=32) (m:=1) (z:=20265) (w:=6407) p33199x3_4 p33199x4_5
private theorem p33199x2_5 : Sum (page 33199) 64 65 (-1876) := join (a:=64) (n:=32) (m:=33) (z:=(-28548)) (w:=26672) p33199x2_3 p33199x3_5
private theorem p33199x0_5 : Sum (page 33199) 0 129 3461 := join (a:=0) (n:=64) (m:=65) (z:=5337) (w:=(-1876)) p33199x0_2 p33199x2_5
private theorem r33199 : Mixed 33199 33200 := rect_one (certify (K:=228) (blocks:=129) (s:=(-1636)) (t:=3461) (by decide +kernel) s33199x0_2 p33199x0_5 (by decide +kernel))
private theorem g33199 : Mixed 33200 33203 := from_sparse (skip_interval (n:=3) (w:=0x81210) (by decide +kernel))
private theorem s33203x0_1 : Sum (candidate 33203) 1 192 478 := checked (by decide +kernel)
private theorem s33203x1_2 : Sum (candidate 33203) 193 35 (-2137) := checked (by decide +kernel)
private theorem s33203x0_2 : Sum (candidate 33203) 1 227 (-1659) := join (a:=1) (n:=192) (m:=35) (z:=478) (w:=(-2137)) s33203x0_1 s33203x1_2
private theorem p33203x0_1 : Sum (page 33203) 0 32 27752 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33203x1_2 : Sum (page 33203) 32 32 (-22445) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33203x0_2 : Sum (page 33203) 0 64 5307 := join (a:=0) (n:=32) (m:=32) (z:=27752) (w:=(-22445)) p33203x0_1 p33203x1_2
private theorem p33203x2_3 : Sum (page 33203) 64 32 (-28520) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33203x3_4 : Sum (page 33203) 96 32 20281 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33203x4_5 : Sum (page 33203) 128 1 6408 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33203x3_5 : Sum (page 33203) 96 33 26689 := join (a:=96) (n:=32) (m:=1) (z:=20281) (w:=6408) p33203x3_4 p33203x4_5
private theorem p33203x2_5 : Sum (page 33203) 64 65 (-1831) := join (a:=64) (n:=32) (m:=33) (z:=(-28520)) (w:=26689) p33203x2_3 p33203x3_5
private theorem p33203x0_5 : Sum (page 33203) 0 129 3476 := join (a:=0) (n:=64) (m:=65) (z:=5307) (w:=(-1831)) p33203x0_2 p33203x2_5
private theorem r33203 : Mixed 33203 33204 := rect_one (certify (K:=227) (blocks:=129) (s:=(-1659)) (t:=3476) (by decide +kernel) s33203x0_2 p33203x0_5 (by decide +kernel))
private theorem g33203 : Mixed 33204 33211 := from_sparse (skip_interval (n:=7) (w:=0x81608018080a04) (by decide +kernel))
private theorem s33211x0_1 : Sum (candidate 33211) 1 192 491 := checked (by decide +kernel)
private theorem s33211x1_2 : Sum (candidate 33211) 193 35 (-2111) := checked (by decide +kernel)
private theorem s33211x0_2 : Sum (candidate 33211) 1 227 (-1620) := join (a:=1) (n:=192) (m:=35) (z:=491) (w:=(-2111)) s33211x0_1 s33211x1_2
private theorem p33211x0_1 : Sum (page 33211) 0 32 27726 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33211x1_2 : Sum (page 33211) 32 32 (-22385) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33211x0_2 : Sum (page 33211) 0 64 5341 := join (a:=0) (n:=32) (m:=32) (z:=27726) (w:=(-22385)) p33211x0_1 p33211x1_2
private theorem p33211x2_3 : Sum (page 33211) 64 32 (-28572) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33211x3_4 : Sum (page 33211) 96 32 20264 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33211x4_5 : Sum (page 33211) 128 1 6404 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33211x3_5 : Sum (page 33211) 96 33 26668 := join (a:=96) (n:=32) (m:=1) (z:=20264) (w:=6404) p33211x3_4 p33211x4_5
private theorem p33211x2_5 : Sum (page 33211) 64 65 (-1904) := join (a:=64) (n:=32) (m:=33) (z:=(-28572)) (w:=26668) p33211x2_3 p33211x3_5
private theorem p33211x0_5 : Sum (page 33211) 0 129 3437 := join (a:=0) (n:=64) (m:=65) (z:=5341) (w:=(-1904)) p33211x0_2 p33211x2_5
private theorem r33211 : Mixed 33211 33212 := rect_one (certify (K:=227) (blocks:=129) (s:=(-1620)) (t:=3437) (by decide +kernel) s33211x0_2 p33211x0_5 (by decide +kernel))
private theorem g33211 : Mixed 33212 33223 := from_sparse (skip_interval (n:=11) (w:=0x91604048087640028080604) (by decide +kernel))
private theorem s33223x0_1 : Sum (candidate 33223) 1 192 435 := checked (by decide +kernel)
private theorem s33223x1_2 : Sum (candidate 33223) 193 35 (-2132) := checked (by decide +kernel)
private theorem s33223x0_2 : Sum (candidate 33223) 1 227 (-1697) := join (a:=1) (n:=192) (m:=35) (z:=435) (w:=(-2132)) s33223x0_1 s33223x1_2
private theorem p33223x0_1 : Sum (page 33223) 0 32 27719 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33223x1_2 : Sum (page 33223) 32 32 (-22257) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33223x0_2 : Sum (page 33223) 0 64 5462 := join (a:=0) (n:=32) (m:=32) (z:=27719) (w:=(-22257)) p33223x0_1 p33223x1_2
private theorem p33223x2_3 : Sum (page 33223) 64 32 (-28563) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33223x3_4 : Sum (page 33223) 96 32 20207 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33223x4_5 : Sum (page 33223) 128 1 6408 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33223x3_5 : Sum (page 33223) 96 33 26615 := join (a:=96) (n:=32) (m:=1) (z:=20207) (w:=6408) p33223x3_4 p33223x4_5
private theorem p33223x2_5 : Sum (page 33223) 64 65 (-1948) := join (a:=64) (n:=32) (m:=33) (z:=(-28563)) (w:=26615) p33223x2_3 p33223x3_5
private theorem p33223x0_5 : Sum (page 33223) 0 129 3514 := join (a:=0) (n:=64) (m:=65) (z:=5462) (w:=(-1948)) p33223x0_2 p33223x2_5
private theorem r33223 : Mixed 33223 33224 := rect_one (certify (K:=227) (blocks:=129) (s:=(-1697)) (t:=3514) (by decide +kernel) s33223x0_2 p33223x0_5 (by decide +kernel))
private theorem g33223 : Mixed 33224 33247 := from_sparse (skip_interval (n:=23) (w:=0x80a04018081a08158083604028094e10018080e044a8080608) (by decide +kernel))
private theorem s33247x0_1 : Sum (candidate 33247) 1 192 525 := checked (by decide +kernel)
private theorem s33247x1_2 : Sum (candidate 33247) 193 35 (-2123) := checked (by decide +kernel)
private theorem s33247x0_2 : Sum (candidate 33247) 1 227 (-1598) := join (a:=1) (n:=192) (m:=35) (z:=525) (w:=(-2123)) s33247x0_1 s33247x1_2
private theorem p33247x0_1 : Sum (page 33247) 0 32 27668 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33247x1_2 : Sum (page 33247) 32 32 (-22414) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33247x0_2 : Sum (page 33247) 0 64 5254 := join (a:=0) (n:=32) (m:=32) (z:=27668) (w:=(-22414)) p33247x0_1 p33247x1_2
private theorem p33247x2_3 : Sum (page 33247) 64 32 (-28399) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33247x3_4 : Sum (page 33247) 96 32 20165 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33247x4_5 : Sum (page 33247) 128 1 6395 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33247x3_5 : Sum (page 33247) 96 33 26560 := join (a:=96) (n:=32) (m:=1) (z:=20165) (w:=6395) p33247x3_4 p33247x4_5
private theorem p33247x2_5 : Sum (page 33247) 64 65 (-1839) := join (a:=64) (n:=32) (m:=33) (z:=(-28399)) (w:=26560) p33247x2_3 p33247x3_5
private theorem p33247x0_5 : Sum (page 33247) 0 129 3415 := join (a:=0) (n:=64) (m:=65) (z:=5254) (w:=(-1839)) p33247x0_2 p33247x2_5
private theorem r33247 : Mixed 33247 33248 := rect_one (certify (K:=227) (blocks:=129) (s:=(-1598)) (t:=3415) (by decide +kernel) s33247x0_2 p33247x0_5 (by decide +kernel))
private theorem g33247 : Mixed 33248 33287 := from_sparse (skip_interval (n:=39) (w:=0x80604298082e4101808d6040c8081208308082204018080a100e8080604278080e08048081604148080620) (by decide +kernel))
private theorem s33287x0_1 : Sum (candidate 33287) 1 192 367 := checked (by decide +kernel)
private theorem s33287x1_2 : Sum (candidate 33287) 193 35 (-2058) := checked (by decide +kernel)
private theorem s33287x0_2 : Sum (candidate 33287) 1 227 (-1691) := join (a:=1) (n:=192) (m:=35) (z:=367) (w:=(-2058)) s33287x0_1 s33287x1_2
private theorem p33287x0_1 : Sum (page 33287) 0 32 27675 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33287x1_2 : Sum (page 33287) 32 32 (-22269) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33287x0_2 : Sum (page 33287) 0 64 5406 := join (a:=0) (n:=32) (m:=32) (z:=27675) (w:=(-22269)) p33287x0_1 p33287x1_2
private theorem p33287x2_3 : Sum (page 33287) 64 32 (-28484) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33287x3_4 : Sum (page 33287) 96 32 20199 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33287x4_5 : Sum (page 33287) 128 1 6387 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33287x3_5 : Sum (page 33287) 96 33 26586 := join (a:=96) (n:=32) (m:=1) (z:=20199) (w:=6387) p33287x3_4 p33287x4_5
private theorem p33287x2_5 : Sum (page 33287) 64 65 (-1898) := join (a:=64) (n:=32) (m:=33) (z:=(-28484)) (w:=26586) p33287x2_3 p33287x3_5
private theorem p33287x0_5 : Sum (page 33287) 0 129 3508 := join (a:=0) (n:=64) (m:=65) (z:=5406) (w:=(-1898)) p33287x0_2 p33287x2_5
private theorem r33287 : Mixed 33287 33288 := rect_one (certify (K:=227) (blocks:=129) (s:=(-1691)) (t:=3508) (by decide +kernel) s33287x0_2 p33287x0_5 (by decide +kernel))
private theorem g33287 : Mixed 33288 33289 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s33289x0_1 : Sum (candidate 33289) 1 192 357 := checked (by decide +kernel)
private theorem s33289x1_2 : Sum (candidate 33289) 193 35 (-2018) := checked (by decide +kernel)
private theorem s33289x0_2 : Sum (candidate 33289) 1 227 (-1661) := join (a:=1) (n:=192) (m:=35) (z:=357) (w:=(-2018)) s33289x0_1 s33289x1_2
private theorem p33289x0_1 : Sum (page 33289) 0 32 27629 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33289x1_2 : Sum (page 33289) 32 32 (-22250) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33289x0_2 : Sum (page 33289) 0 64 5379 := join (a:=0) (n:=32) (m:=32) (z:=27629) (w:=(-22250)) p33289x0_1 p33289x1_2
private theorem p33289x2_3 : Sum (page 33289) 64 32 (-28492) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33289x3_4 : Sum (page 33289) 96 32 20205 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33289x4_5 : Sum (page 33289) 128 1 6386 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33289x3_5 : Sum (page 33289) 96 33 26591 := join (a:=96) (n:=32) (m:=1) (z:=20205) (w:=6386) p33289x3_4 p33289x4_5
private theorem p33289x2_5 : Sum (page 33289) 64 65 (-1901) := join (a:=64) (n:=32) (m:=33) (z:=(-28492)) (w:=26591) p33289x2_3 p33289x3_5
private theorem p33289x0_5 : Sum (page 33289) 0 129 3478 := join (a:=0) (n:=64) (m:=65) (z:=5379) (w:=(-1901)) p33289x0_2 p33289x2_5
private theorem r33289 : Mixed 33289 33290 := rect_one (certify (K:=227) (blocks:=129) (s:=(-1661)) (t:=3478) (by decide +kernel) s33289x0_2 p33289x0_5 (by decide +kernel))
private theorem g33289 : Mixed 33290 33301 := from_sparse (skip_interval (n:=11) (w:=0x100e02018400a02548111202) (by decide +kernel))
private theorem s33301x0_1 : Sum (candidate 33301) 1 192 284 := checked (by decide +kernel)
private theorem s33301x1_2 : Sum (candidate 33301) 193 35 (-2001) := checked (by decide +kernel)
private theorem s33301x0_2 : Sum (candidate 33301) 1 227 (-1717) := join (a:=1) (n:=192) (m:=35) (z:=284) (w:=(-2001)) s33301x0_1 s33301x1_2
private theorem p33301x0_1 : Sum (page 33301) 0 32 27678 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33301x1_2 : Sum (page 33301) 32 32 (-22267) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33301x0_2 : Sum (page 33301) 0 64 5411 := join (a:=0) (n:=32) (m:=32) (z:=27678) (w:=(-22267)) p33301x0_1 p33301x1_2
private theorem p33301x2_3 : Sum (page 33301) 64 32 (-28488) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33301x3_4 : Sum (page 33301) 96 32 20228 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33301x4_5 : Sum (page 33301) 128 1 6383 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33301x3_5 : Sum (page 33301) 96 33 26611 := join (a:=96) (n:=32) (m:=1) (z:=20228) (w:=6383) p33301x3_4 p33301x4_5
private theorem p33301x2_5 : Sum (page 33301) 64 65 (-1877) := join (a:=64) (n:=32) (m:=33) (z:=(-28488)) (w:=26611) p33301x2_3 p33301x3_5
private theorem p33301x0_5 : Sum (page 33301) 0 129 3534 := join (a:=0) (n:=64) (m:=65) (z:=5411) (w:=(-1877)) p33301x0_2 p33301x2_5
private theorem r33301 : Mixed 33301 33302 := rect_one (certify (K:=227) (blocks:=129) (s:=(-1717)) (t:=3534) (by decide +kernel) s33301x0_2 p33301x0_5 (by decide +kernel))
private theorem g33301 : Mixed 33302 33311 := from_sparse (skip_interval (n:=9) (w:=0x2048102602028200602) (by decide +kernel))
private theorem s33311x0_1 : Sum (candidate 33311) 1 192 352 := checked (by decide +kernel)
private theorem s33311x1_2 : Sum (candidate 33311) 193 35 (-2026) := checked (by decide +kernel)
private theorem s33311x0_2 : Sum (candidate 33311) 1 227 (-1674) := join (a:=1) (n:=192) (m:=35) (z:=352) (w:=(-2026)) s33311x0_1 s33311x1_2
private theorem p33311x0_1 : Sum (page 33311) 0 32 27679 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33311x1_2 : Sum (page 33311) 32 32 (-22304) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33311x0_2 : Sum (page 33311) 0 64 5375 := join (a:=0) (n:=32) (m:=32) (z:=27679) (w:=(-22304)) p33311x0_1 p33311x1_2
private theorem p33311x2_3 : Sum (page 33311) 64 32 (-28469) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33311x3_4 : Sum (page 33311) 96 32 20210 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33311x4_5 : Sum (page 33311) 128 1 6375 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33311x3_5 : Sum (page 33311) 96 33 26585 := join (a:=96) (n:=32) (m:=1) (z:=20210) (w:=6375) p33311x3_4 p33311x4_5
private theorem p33311x2_5 : Sum (page 33311) 64 65 (-1884) := join (a:=64) (n:=32) (m:=33) (z:=(-28469)) (w:=26585) p33311x2_3 p33311x3_5
private theorem p33311x0_5 : Sum (page 33311) 0 129 3491 := join (a:=0) (n:=64) (m:=65) (z:=5375) (w:=(-1884)) p33311x0_2 p33311x2_5
private theorem r33311 : Mixed 33311 33312 := rect_one (certify (K:=227) (blocks:=129) (s:=(-1674)) (t:=3491) (by decide +kernel) s33311x0_2 p33311x0_5 (by decide +kernel))
private theorem g33311 : Mixed 33312 33317 := from_sparse (skip_interval (n:=5) (w:=0x4018080e20) (by decide +kernel))
private theorem s33317x0_1 : Sum (candidate 33317) 1 192 299 := checked (by decide +kernel)
private theorem s33317x1_2 : Sum (candidate 33317) 193 35 (-2009) := checked (by decide +kernel)
private theorem s33317x0_2 : Sum (candidate 33317) 1 227 (-1710) := join (a:=1) (n:=192) (m:=35) (z:=299) (w:=(-2009)) s33317x0_1 s33317x1_2
private theorem p33317x0_1 : Sum (page 33317) 0 32 27621 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33317x1_2 : Sum (page 33317) 32 32 (-22299) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33317x0_2 : Sum (page 33317) 0 64 5322 := join (a:=0) (n:=32) (m:=32) (z:=27621) (w:=(-22299)) p33317x0_1 p33317x1_2
private theorem p33317x2_3 : Sum (page 33317) 64 32 (-28376) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33317x3_4 : Sum (page 33317) 96 32 20210 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33317x4_5 : Sum (page 33317) 128 1 6371 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33317x3_5 : Sum (page 33317) 96 33 26581 := join (a:=96) (n:=32) (m:=1) (z:=20210) (w:=6371) p33317x3_4 p33317x4_5
private theorem p33317x2_5 : Sum (page 33317) 64 65 (-1795) := join (a:=64) (n:=32) (m:=33) (z:=(-28376)) (w:=26581) p33317x2_3 p33317x3_5
private theorem p33317x0_5 : Sum (page 33317) 0 129 3527 := join (a:=0) (n:=64) (m:=65) (z:=5322) (w:=(-1795)) p33317x0_2 p33317x2_5
private theorem r33317 : Mixed 33317 33318 := rect_one (certify (K:=227) (blocks:=129) (s:=(-1710)) (t:=3527) (by decide +kernel) s33317x0_2 p33317x0_5 (by decide +kernel))
private theorem g33317 : Mixed 33318 33329 := from_sparse (skip_interval (n:=11) (w:=0x4012020c8105e02018201602) (by decide +kernel))
private theorem s33329x0_1 : Sum (candidate 33329) 1 192 322 := checked (by decide +kernel)
private theorem s33329x1_2 : Sum (candidate 33329) 193 35 (-2048) := checked (by decide +kernel)
private theorem s33329x0_2 : Sum (candidate 33329) 1 227 (-1726) := join (a:=1) (n:=192) (m:=35) (z:=322) (w:=(-2048)) s33329x0_1 s33329x1_2
private theorem p33329x0_1 : Sum (page 33329) 0 32 27640 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33329x1_2 : Sum (page 33329) 32 32 (-22292) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33329x0_2 : Sum (page 33329) 0 64 5348 := join (a:=0) (n:=32) (m:=32) (z:=27640) (w:=(-22292)) p33329x0_1 p33329x1_2
private theorem p33329x2_3 : Sum (page 33329) 64 32 (-28360) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33329x3_4 : Sum (page 33329) 96 32 20178 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33329x4_5 : Sum (page 33329) 128 1 6377 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33329x3_5 : Sum (page 33329) 96 33 26555 := join (a:=96) (n:=32) (m:=1) (z:=20178) (w:=6377) p33329x3_4 p33329x4_5
private theorem p33329x2_5 : Sum (page 33329) 64 65 (-1805) := join (a:=64) (n:=32) (m:=33) (z:=(-28360)) (w:=26555) p33329x2_3 p33329x3_5
private theorem p33329x0_5 : Sum (page 33329) 0 129 3543 := join (a:=0) (n:=64) (m:=65) (z:=5348) (w:=(-1805)) p33329x0_2 p33329x2_5
private theorem r33329 : Mixed 33329 33330 := rect_one (certify (K:=227) (blocks:=129) (s:=(-1726)) (t:=3543) (by decide +kernel) s33329x0_2 p33329x0_5 (by decide +kernel))
private theorem g33329 : Mixed 33330 33331 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s33331x0_1 : Sum (candidate 33331) 1 192 302 := checked (by decide +kernel)
private theorem s33331x1_2 : Sum (candidate 33331) 193 35 (-2052) := checked (by decide +kernel)
private theorem s33331x0_2 : Sum (candidate 33331) 1 227 (-1750) := join (a:=1) (n:=192) (m:=35) (z:=302) (w:=(-2052)) s33331x0_1 s33331x1_2
private theorem p33331x0_1 : Sum (page 33331) 0 32 27648 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33331x1_2 : Sum (page 33331) 32 32 (-22286) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33331x0_2 : Sum (page 33331) 0 64 5362 := join (a:=0) (n:=32) (m:=32) (z:=27648) (w:=(-22286)) p33331x0_1 p33331x1_2
private theorem p33331x2_3 : Sum (page 33331) 64 32 (-28362) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33331x3_4 : Sum (page 33331) 96 32 20187 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33331x4_5 : Sum (page 33331) 128 1 6380 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33331x3_5 : Sum (page 33331) 96 33 26567 := join (a:=96) (n:=32) (m:=1) (z:=20187) (w:=6380) p33331x3_4 p33331x4_5
private theorem p33331x2_5 : Sum (page 33331) 64 65 (-1795) := join (a:=64) (n:=32) (m:=33) (z:=(-28362)) (w:=26567) p33331x2_3 p33331x3_5
private theorem p33331x0_5 : Sum (page 33331) 0 129 3567 := join (a:=0) (n:=64) (m:=65) (z:=5362) (w:=(-1795)) p33331x0_2 p33331x2_5
private theorem r33331 : Mixed 33331 33332 := rect_one (certify (K:=227) (blocks:=129) (s:=(-1750)) (t:=3567) (by decide +kernel) s33331x0_2 p33331x0_5 (by decide +kernel))
private theorem g33331 : Mixed 33332 33343 := from_sparse (skip_interval (n:=11) (w:=0x80e04018082208028080604) (by decide +kernel))
private theorem s33343x0_1 : Sum (candidate 33343) 1 192 338 := checked (by decide +kernel)
private theorem s33343x1_2 : Sum (candidate 33343) 193 35 (-2060) := checked (by decide +kernel)
private theorem s33343x0_2 : Sum (candidate 33343) 1 227 (-1722) := join (a:=1) (n:=192) (m:=35) (z:=338) (w:=(-2060)) s33343x0_1 s33343x1_2
private theorem p33343x0_1 : Sum (page 33343) 0 32 27657 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33343x1_2 : Sum (page 33343) 32 32 (-22309) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33343x0_2 : Sum (page 33343) 0 64 5348 := join (a:=0) (n:=32) (m:=32) (z:=27657) (w:=(-22309)) p33343x0_1 p33343x1_2
private theorem p33343x2_3 : Sum (page 33343) 64 32 (-28390) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33343x3_4 : Sum (page 33343) 96 32 20199 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33343x4_5 : Sum (page 33343) 128 1 6382 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33343x3_5 : Sum (page 33343) 96 33 26581 := join (a:=96) (n:=32) (m:=1) (z:=20199) (w:=6382) p33343x3_4 p33343x4_5
private theorem p33343x2_5 : Sum (page 33343) 64 65 (-1809) := join (a:=64) (n:=32) (m:=33) (z:=(-28390)) (w:=26581) p33343x2_3 p33343x3_5
private theorem p33343x0_5 : Sum (page 33343) 0 129 3539 := join (a:=0) (n:=64) (m:=65) (z:=5348) (w:=(-1809)) p33343x0_2 p33343x2_5
private theorem r33343 : Mixed 33343 33344 := rect_one (certify (K:=227) (blocks:=129) (s:=(-1722)) (t:=3539) (by decide +kernel) s33343x0_2 p33343x0_5 (by decide +kernel))
private theorem g33343 : Mixed 33344 33347 := from_sparse (skip_interval (n:=3) (w:=0x83640) (by decide +kernel))
private theorem h0_1 : Mixed 32843 32844 := r32843
private theorem h1_2 : Mixed 32844 32869 := g32843
private theorem h2_3 : Mixed 32869 32870 := r32869
private theorem h1_3 : Mixed 32844 32870 := mixed_join (b:=32869) h1_2 h2_3
private theorem h0_3 : Mixed 32843 32870 := mixed_join (b:=32844) h0_1 h1_3
private theorem h3_4 : Mixed 32870 32887 := g32869
private theorem h4_5 : Mixed 32887 32888 := r32887
private theorem h5_6 : Mixed 32888 32909 := g32887
private theorem h4_6 : Mixed 32887 32909 := mixed_join (b:=32888) h4_5 h5_6
private theorem h3_6 : Mixed 32870 32909 := mixed_join (b:=32887) h3_4 h4_6
private theorem h0_6 : Mixed 32843 32909 := mixed_join (b:=32870) h0_3 h3_6
private theorem h6_7 : Mixed 32909 32910 := r32909
private theorem h7_8 : Mixed 32910 32911 := g32909
private theorem h8_9 : Mixed 32911 32912 := r32911
private theorem h7_9 : Mixed 32910 32912 := mixed_join (b:=32911) h7_8 h8_9
private theorem h6_9 : Mixed 32909 32912 := mixed_join (b:=32910) h6_7 h7_9
private theorem h9_10 : Mixed 32912 32917 := g32911
private theorem h10_11 : Mixed 32917 32918 := r32917
private theorem h11_12 : Mixed 32918 32933 := g32917
private theorem h10_12 : Mixed 32917 32933 := mixed_join (b:=32918) h10_11 h11_12
private theorem h9_12 : Mixed 32912 32933 := mixed_join (b:=32917) h9_10 h10_12
private theorem h6_12 : Mixed 32909 32933 := mixed_join (b:=32912) h6_9 h9_12
private theorem h0_12 : Mixed 32843 32933 := mixed_join (b:=32909) h0_6 h6_12
private theorem h12_13 : Mixed 32933 32934 := r32933
private theorem h13_14 : Mixed 32934 32939 := g32933
private theorem h14_15 : Mixed 32939 32940 := r32939
private theorem h13_15 : Mixed 32934 32940 := mixed_join (b:=32939) h13_14 h14_15
private theorem h12_15 : Mixed 32933 32940 := mixed_join (b:=32934) h12_13 h13_15
private theorem h15_16 : Mixed 32940 32941 := g32939
private theorem h16_17 : Mixed 32941 32942 := r32941
private theorem h17_18 : Mixed 32942 32957 := g32941
private theorem h16_18 : Mixed 32941 32957 := mixed_join (b:=32942) h16_17 h17_18
private theorem h15_18 : Mixed 32940 32957 := mixed_join (b:=32941) h15_16 h16_18
private theorem h12_18 : Mixed 32933 32957 := mixed_join (b:=32940) h12_15 h15_18
private theorem h18_19 : Mixed 32957 32958 := r32957
private theorem h19_20 : Mixed 32958 32969 := g32957
private theorem h20_21 : Mixed 32969 32970 := r32969
private theorem h19_21 : Mixed 32958 32970 := mixed_join (b:=32969) h19_20 h20_21
private theorem h18_21 : Mixed 32957 32970 := mixed_join (b:=32958) h18_19 h19_21
private theorem h21_22 : Mixed 32970 32971 := g32969
private theorem h22_23 : Mixed 32971 32972 := r32971
private theorem h23_24 : Mixed 32972 32983 := g32971
private theorem h22_24 : Mixed 32971 32983 := mixed_join (b:=32972) h22_23 h23_24
private theorem h21_24 : Mixed 32970 32983 := mixed_join (b:=32971) h21_22 h22_24
private theorem h18_24 : Mixed 32957 32983 := mixed_join (b:=32970) h18_21 h21_24
private theorem h12_24 : Mixed 32933 32983 := mixed_join (b:=32957) h12_18 h18_24
private theorem h0_24 : Mixed 32843 32983 := mixed_join (b:=32933) h0_12 h12_24
private theorem h24_25 : Mixed 32983 32984 := r32983
private theorem h25_26 : Mixed 32984 32987 := g32983
private theorem h26_27 : Mixed 32987 32988 := r32987
private theorem h25_27 : Mixed 32984 32988 := mixed_join (b:=32987) h25_26 h26_27
private theorem h24_27 : Mixed 32983 32988 := mixed_join (b:=32984) h24_25 h25_27
private theorem h27_28 : Mixed 32988 32993 := g32987
private theorem h28_29 : Mixed 32993 32994 := r32993
private theorem h29_30 : Mixed 32994 32999 := g32993
private theorem h28_30 : Mixed 32993 32999 := mixed_join (b:=32994) h28_29 h29_30
private theorem h27_30 : Mixed 32988 32999 := mixed_join (b:=32993) h27_28 h28_30
private theorem h24_30 : Mixed 32983 32999 := mixed_join (b:=32988) h24_27 h27_30
private theorem h30_31 : Mixed 32999 33000 := r32999
private theorem h31_32 : Mixed 33000 33013 := g32999
private theorem h32_33 : Mixed 33013 33014 := r33013
private theorem h31_33 : Mixed 33000 33014 := mixed_join (b:=33013) h31_32 h32_33
private theorem h30_33 : Mixed 32999 33014 := mixed_join (b:=33000) h30_31 h31_33
private theorem h33_34 : Mixed 33014 33023 := g33013
private theorem h34_35 : Mixed 33023 33024 := r33023
private theorem h35_36 : Mixed 33024 33029 := g33023
private theorem h34_36 : Mixed 33023 33029 := mixed_join (b:=33024) h34_35 h35_36
private theorem h33_36 : Mixed 33014 33029 := mixed_join (b:=33023) h33_34 h34_36
private theorem h30_36 : Mixed 32999 33029 := mixed_join (b:=33014) h30_33 h33_36
private theorem h24_36 : Mixed 32983 33029 := mixed_join (b:=32999) h24_30 h30_36
private theorem h36_37 : Mixed 33029 33030 := r33029
private theorem h37_38 : Mixed 33030 33037 := g33029
private theorem h38_39 : Mixed 33037 33038 := r33037
private theorem h37_39 : Mixed 33030 33038 := mixed_join (b:=33037) h37_38 h38_39
private theorem h36_39 : Mixed 33029 33038 := mixed_join (b:=33030) h36_37 h37_39
private theorem h39_40 : Mixed 33038 33049 := g33037
private theorem h40_41 : Mixed 33049 33050 := r33049
private theorem h41_42 : Mixed 33050 33053 := g33049
private theorem h40_42 : Mixed 33049 33053 := mixed_join (b:=33050) h40_41 h41_42
private theorem h39_42 : Mixed 33038 33053 := mixed_join (b:=33049) h39_40 h40_42
private theorem h36_42 : Mixed 33029 33053 := mixed_join (b:=33038) h36_39 h39_42
private theorem h42_43 : Mixed 33053 33054 := r33053
private theorem h43_44 : Mixed 33054 33071 := g33053
private theorem h44_45 : Mixed 33071 33072 := r33071
private theorem h43_45 : Mixed 33054 33072 := mixed_join (b:=33071) h43_44 h44_45
private theorem h42_45 : Mixed 33053 33072 := mixed_join (b:=33054) h42_43 h43_45
private theorem h45_46 : Mixed 33072 33073 := g33071
private theorem h46_47 : Mixed 33073 33074 := r33073
private theorem h47_48 : Mixed 33074 33083 := g33073
private theorem h46_48 : Mixed 33073 33083 := mixed_join (b:=33074) h46_47 h47_48
private theorem h45_48 : Mixed 33072 33083 := mixed_join (b:=33073) h45_46 h46_48
private theorem h42_48 : Mixed 33053 33083 := mixed_join (b:=33072) h42_45 h45_48
private theorem h36_48 : Mixed 33029 33083 := mixed_join (b:=33053) h36_42 h42_48
private theorem h24_48 : Mixed 32983 33083 := mixed_join (b:=33029) h24_36 h36_48
private theorem h0_48 : Mixed 32843 33083 := mixed_join (b:=32983) h0_24 h24_48
private theorem h48_49 : Mixed 33083 33084 := r33083
private theorem h49_50 : Mixed 33084 33091 := g33083
private theorem h50_51 : Mixed 33091 33092 := r33091
private theorem h49_51 : Mixed 33084 33092 := mixed_join (b:=33091) h49_50 h50_51
private theorem h48_51 : Mixed 33083 33092 := mixed_join (b:=33084) h48_49 h49_51
private theorem h51_52 : Mixed 33092 33107 := g33091
private theorem h52_53 : Mixed 33107 33108 := r33107
private theorem h53_54 : Mixed 33108 33113 := g33107
private theorem h52_54 : Mixed 33107 33113 := mixed_join (b:=33108) h52_53 h53_54
private theorem h51_54 : Mixed 33092 33113 := mixed_join (b:=33107) h51_52 h52_54
private theorem h48_54 : Mixed 33083 33113 := mixed_join (b:=33092) h48_51 h51_54
private theorem h54_55 : Mixed 33113 33114 := r33113
private theorem h55_56 : Mixed 33114 33119 := g33113
private theorem h56_57 : Mixed 33119 33120 := r33119
private theorem h55_57 : Mixed 33114 33120 := mixed_join (b:=33119) h55_56 h56_57
private theorem h54_57 : Mixed 33113 33120 := mixed_join (b:=33114) h54_55 h55_57
private theorem h57_58 : Mixed 33120 33149 := g33119
private theorem h58_59 : Mixed 33149 33150 := r33149
private theorem h59_60 : Mixed 33150 33151 := g33149
private theorem h58_60 : Mixed 33149 33151 := mixed_join (b:=33150) h58_59 h59_60
private theorem h57_60 : Mixed 33120 33151 := mixed_join (b:=33149) h57_58 h58_60
private theorem h54_60 : Mixed 33113 33151 := mixed_join (b:=33120) h54_57 h57_60
private theorem h48_60 : Mixed 33083 33151 := mixed_join (b:=33113) h48_54 h54_60
private theorem h60_61 : Mixed 33151 33152 := r33151
private theorem h61_62 : Mixed 33152 33161 := g33151
private theorem h62_63 : Mixed 33161 33162 := r33161
private theorem h61_63 : Mixed 33152 33162 := mixed_join (b:=33161) h61_62 h62_63
private theorem h60_63 : Mixed 33151 33162 := mixed_join (b:=33152) h60_61 h61_63
private theorem h63_64 : Mixed 33162 33179 := g33161
private theorem h64_65 : Mixed 33179 33180 := r33179
private theorem h65_66 : Mixed 33180 33181 := g33179
private theorem h64_66 : Mixed 33179 33181 := mixed_join (b:=33180) h64_65 h65_66
private theorem h63_66 : Mixed 33162 33181 := mixed_join (b:=33179) h63_64 h64_66
private theorem h60_66 : Mixed 33151 33181 := mixed_join (b:=33162) h60_63 h63_66
private theorem h66_67 : Mixed 33181 33182 := r33181
private theorem h67_68 : Mixed 33182 33191 := g33181
private theorem h68_69 : Mixed 33191 33192 := r33191
private theorem h67_69 : Mixed 33182 33192 := mixed_join (b:=33191) h67_68 h68_69
private theorem h66_69 : Mixed 33181 33192 := mixed_join (b:=33182) h66_67 h67_69
private theorem h69_70 : Mixed 33192 33199 := g33191
private theorem h70_71 : Mixed 33199 33200 := r33199
private theorem h71_72 : Mixed 33200 33203 := g33199
private theorem h70_72 : Mixed 33199 33203 := mixed_join (b:=33200) h70_71 h71_72
private theorem h69_72 : Mixed 33192 33203 := mixed_join (b:=33199) h69_70 h70_72
private theorem h66_72 : Mixed 33181 33203 := mixed_join (b:=33192) h66_69 h69_72
private theorem h60_72 : Mixed 33151 33203 := mixed_join (b:=33181) h60_66 h66_72
private theorem h48_72 : Mixed 33083 33203 := mixed_join (b:=33151) h48_60 h60_72
private theorem h72_73 : Mixed 33203 33204 := r33203
private theorem h73_74 : Mixed 33204 33211 := g33203
private theorem h74_75 : Mixed 33211 33212 := r33211
private theorem h73_75 : Mixed 33204 33212 := mixed_join (b:=33211) h73_74 h74_75
private theorem h72_75 : Mixed 33203 33212 := mixed_join (b:=33204) h72_73 h73_75
private theorem h75_76 : Mixed 33212 33223 := g33211
private theorem h76_77 : Mixed 33223 33224 := r33223
private theorem h77_78 : Mixed 33224 33247 := g33223
private theorem h76_78 : Mixed 33223 33247 := mixed_join (b:=33224) h76_77 h77_78
private theorem h75_78 : Mixed 33212 33247 := mixed_join (b:=33223) h75_76 h76_78
private theorem h72_78 : Mixed 33203 33247 := mixed_join (b:=33212) h72_75 h75_78
private theorem h78_79 : Mixed 33247 33248 := r33247
private theorem h79_80 : Mixed 33248 33287 := g33247
private theorem h80_81 : Mixed 33287 33288 := r33287
private theorem h79_81 : Mixed 33248 33288 := mixed_join (b:=33287) h79_80 h80_81
private theorem h78_81 : Mixed 33247 33288 := mixed_join (b:=33248) h78_79 h79_81
private theorem h81_82 : Mixed 33288 33289 := g33287
private theorem h82_83 : Mixed 33289 33290 := r33289
private theorem h83_84 : Mixed 33290 33301 := g33289
private theorem h82_84 : Mixed 33289 33301 := mixed_join (b:=33290) h82_83 h83_84
private theorem h81_84 : Mixed 33288 33301 := mixed_join (b:=33289) h81_82 h82_84
private theorem h78_84 : Mixed 33247 33301 := mixed_join (b:=33288) h78_81 h81_84
private theorem h72_84 : Mixed 33203 33301 := mixed_join (b:=33247) h72_78 h78_84
private theorem h84_85 : Mixed 33301 33302 := r33301
private theorem h85_86 : Mixed 33302 33311 := g33301
private theorem h86_87 : Mixed 33311 33312 := r33311
private theorem h85_87 : Mixed 33302 33312 := mixed_join (b:=33311) h85_86 h86_87
private theorem h84_87 : Mixed 33301 33312 := mixed_join (b:=33302) h84_85 h85_87
private theorem h87_88 : Mixed 33312 33317 := g33311
private theorem h88_89 : Mixed 33317 33318 := r33317
private theorem h89_90 : Mixed 33318 33329 := g33317
private theorem h88_90 : Mixed 33317 33329 := mixed_join (b:=33318) h88_89 h89_90
private theorem h87_90 : Mixed 33312 33329 := mixed_join (b:=33317) h87_88 h88_90
private theorem h84_90 : Mixed 33301 33329 := mixed_join (b:=33312) h84_87 h87_90
private theorem h90_91 : Mixed 33329 33330 := r33329
private theorem h91_92 : Mixed 33330 33331 := g33329
private theorem h92_93 : Mixed 33331 33332 := r33331
private theorem h91_93 : Mixed 33330 33332 := mixed_join (b:=33331) h91_92 h92_93
private theorem h90_93 : Mixed 33329 33332 := mixed_join (b:=33330) h90_91 h91_93
private theorem h93_94 : Mixed 33332 33343 := g33331
private theorem h94_95 : Mixed 33343 33344 := r33343
private theorem h95_96 : Mixed 33344 33347 := g33343
private theorem h94_96 : Mixed 33343 33347 := mixed_join (b:=33344) h94_95 h95_96
private theorem h93_96 : Mixed 33332 33347 := mixed_join (b:=33343) h93_94 h94_96
private theorem h90_96 : Mixed 33329 33347 := mixed_join (b:=33332) h90_93 h93_96
private theorem h84_96 : Mixed 33301 33347 := mixed_join (b:=33329) h84_90 h90_96
private theorem h72_96 : Mixed 33203 33347 := mixed_join (b:=33301) h72_84 h84_96
private theorem h48_96 : Mixed 33083 33347 := mixed_join (b:=33203) h48_72 h72_96
private theorem h0_96 : Mixed 32843 33347 := mixed_join (b:=33083) h0_48 h48_96
public theorem rows : Mixed 32843 33347 := h0_96
end ButheNumeric.Rect.RectGroup075
