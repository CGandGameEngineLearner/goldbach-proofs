module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup178
private theorem s86861x0_1 : Sum (candidate 86861) 1 140 (-544) := checked (by decide +kernel)
private theorem p86861x0_1 : Sum (page 86861) 0 32 10594 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86861x1_2 : Sum (page 86861) 32 32 (-8481) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86861x2_3 : Sum (page 86861) 64 16 (-4508) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86861x1_3 : Sum (page 86861) 32 48 (-12989) := join (a:=32) (n:=32) (m:=16) (z:=(-8481)) (w:=(-4508)) p86861x1_2 p86861x2_3
private theorem p86861x0_3 : Sum (page 86861) 0 80 (-2395) := join (a:=0) (n:=32) (m:=48) (z:=10594) (w:=(-12989)) p86861x0_1 p86861x1_3
private theorem r86861 : Mixed 86861 86862 := rect_one (certify (K:=140) (blocks:=80) (s:=(-544)) (t:=(-2395)) (by decide +kernel) s86861x0_1 p86861x0_3 (by decide +kernel))
private theorem g86861 : Mixed 86862 86869 := from_sparse (skip_interval (n:=7) (w:=0x101602018400e02) (by decide +kernel))
private theorem s86869x0_1 : Sum (candidate 86869) 1 140 (-556) := checked (by decide +kernel)
private theorem p86869x0_1 : Sum (page 86869) 0 32 10583 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86869x1_2 : Sum (page 86869) 32 32 (-8455) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86869x2_3 : Sum (page 86869) 64 16 (-4511) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86869x1_3 : Sum (page 86869) 32 48 (-12966) := join (a:=32) (n:=32) (m:=16) (z:=(-8455)) (w:=(-4511)) p86869x1_2 p86869x2_3
private theorem p86869x0_3 : Sum (page 86869) 0 80 (-2383) := join (a:=0) (n:=32) (m:=48) (z:=10583) (w:=(-12966)) p86869x0_1 p86869x1_3
private theorem r86869 : Mixed 86869 86870 := rect_one (certify (K:=140) (blocks:=80) (s:=(-556)) (t:=(-2383)) (by decide +kernel) s86869x0_1 p86869x0_3 (by decide +kernel))
private theorem g86869 : Mixed 86870 86923 := from_sparse (skip_interval (n:=53) (w:=0x20882006020b8100a0228a001602748100602028205e020181086023884012020f8100e020182022020281006028d8801a02048111602368200602) (by decide +kernel))
private theorem s86923x0_1 : Sum (candidate 86923) 1 140 (-602) := checked (by decide +kernel)
private theorem p86923x0_1 : Sum (page 86923) 0 32 10616 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86923x1_2 : Sum (page 86923) 32 32 (-8501) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86923x2_3 : Sum (page 86923) 64 16 (-4452) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86923x1_3 : Sum (page 86923) 32 48 (-12953) := join (a:=32) (n:=32) (m:=16) (z:=(-8501)) (w:=(-4452)) p86923x1_2 p86923x2_3
private theorem p86923x0_3 : Sum (page 86923) 0 80 (-2337) := join (a:=0) (n:=32) (m:=48) (z:=10616) (w:=(-12953)) p86923x0_1 p86923x1_3
private theorem r86923 : Mixed 86923 86924 := rect_one (certify (K:=140) (blocks:=80) (s:=(-602)) (t:=(-2337)) (by decide +kernel) s86923x0_1 p86923x0_3 (by decide +kernel))
private theorem g86923 : Mixed 86924 86927 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s86927x0_1 : Sum (candidate 86927) 1 140 (-621) := checked (by decide +kernel)
private theorem p86927x0_1 : Sum (page 86927) 0 32 10625 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86927x1_2 : Sum (page 86927) 32 32 (-8493) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86927x2_3 : Sum (page 86927) 64 16 (-4450) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86927x1_3 : Sum (page 86927) 32 48 (-12943) := join (a:=32) (n:=32) (m:=16) (z:=(-8493)) (w:=(-4450)) p86927x1_2 p86927x2_3
private theorem p86927x0_3 : Sum (page 86927) 0 80 (-2318) := join (a:=0) (n:=32) (m:=48) (z:=10625) (w:=(-12943)) p86927x0_1 p86927x1_3
private theorem r86927 : Mixed 86927 86928 := rect_one (certify (K:=140) (blocks:=80) (s:=(-621)) (t:=(-2318)) (by decide +kernel) s86927x0_1 p86927x0_3 (by decide +kernel))
private theorem g86927 : Mixed 86928 86929 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s86929x0_1 : Sum (candidate 86929) 1 140 (-612) := checked (by decide +kernel)
private theorem p86929x0_1 : Sum (page 86929) 0 32 10620 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86929x1_2 : Sum (page 86929) 32 32 (-8490) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86929x2_3 : Sum (page 86929) 64 16 (-4457) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86929x1_3 : Sum (page 86929) 32 48 (-12947) := join (a:=32) (n:=32) (m:=16) (z:=(-8490)) (w:=(-4457)) p86929x1_2 p86929x2_3
private theorem p86929x0_3 : Sum (page 86929) 0 80 (-2327) := join (a:=0) (n:=32) (m:=48) (z:=10620) (w:=(-12947)) p86929x0_1 p86929x1_3
private theorem r86929 : Mixed 86929 86930 := rect_one (certify (K:=140) (blocks:=80) (s:=(-612)) (t:=(-2327)) (by decide +kernel) s86929x0_1 p86929x0_3 (by decide +kernel))
private theorem g86929 : Mixed 86930 86939 := from_sparse (skip_interval (n:=9) (w:=0x2018200a02038101202) (by decide +kernel))
private theorem s86939x0_1 : Sum (candidate 86939) 1 140 (-618) := checked (by decide +kernel)
private theorem p86939x0_1 : Sum (page 86939) 0 32 10587 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86939x1_2 : Sum (page 86939) 32 32 (-8473) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86939x2_3 : Sum (page 86939) 64 16 (-4435) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86939x1_3 : Sum (page 86939) 32 48 (-12908) := join (a:=32) (n:=32) (m:=16) (z:=(-8473)) (w:=(-4435)) p86939x1_2 p86939x2_3
private theorem p86939x0_3 : Sum (page 86939) 0 80 (-2321) := join (a:=0) (n:=32) (m:=48) (z:=10587) (w:=(-12908)) p86939x0_1 p86939x1_3
private theorem r86939 : Mixed 86939 86940 := rect_one (certify (K:=140) (blocks:=80) (s:=(-618)) (t:=(-2321)) (by decide +kernel) s86939x0_1 p86939x0_3 (by decide +kernel))
private theorem g86939 : Mixed 86940 86951 := from_sparse (skip_interval (n:=11) (w:=0x81204038080a2001809c604) (by decide +kernel))
private theorem s86951x0_1 : Sum (candidate 86951) 1 140 (-649) := checked (by decide +kernel)
private theorem p86951x0_1 : Sum (page 86951) 0 32 10601 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86951x1_2 : Sum (page 86951) 32 32 (-8470) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86951x2_3 : Sum (page 86951) 64 16 (-4421) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86951x1_3 : Sum (page 86951) 32 48 (-12891) := join (a:=32) (n:=32) (m:=16) (z:=(-8470)) (w:=(-4421)) p86951x1_2 p86951x2_3
private theorem p86951x0_3 : Sum (page 86951) 0 80 (-2290) := join (a:=0) (n:=32) (m:=48) (z:=10601) (w:=(-12891)) p86951x0_1 p86951x1_3
private theorem r86951 : Mixed 86951 86952 := rect_one (certify (K:=140) (blocks:=80) (s:=(-649)) (t:=(-2290)) (by decide +kernel) s86951x0_1 p86951x0_3 (by decide +kernel))
private theorem g86951 : Mixed 86952 86959 := from_sparse (skip_interval (n:=7) (w:=0x81a0401808b208) (by decide +kernel))
private theorem s86959x0_1 : Sum (candidate 86959) 1 140 (-609) := checked (by decide +kernel)
private theorem p86959x0_1 : Sum (page 86959) 0 32 10572 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86959x1_2 : Sum (page 86959) 32 32 (-8482) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86959x2_3 : Sum (page 86959) 64 16 (-4420) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86959x1_3 : Sum (page 86959) 32 48 (-12902) := join (a:=32) (n:=32) (m:=16) (z:=(-8482)) (w:=(-4420)) p86959x1_2 p86959x2_3
private theorem p86959x0_3 : Sum (page 86959) 0 80 (-2330) := join (a:=0) (n:=32) (m:=48) (z:=10572) (w:=(-12902)) p86959x0_1 p86959x1_3
private theorem r86959 : Mixed 86959 86960 := rect_one (certify (K:=140) (blocks:=80) (s:=(-609)) (t:=(-2330)) (by decide +kernel) s86959x0_1 p86959x0_3 (by decide +kernel))
private theorem g86959 : Mixed 86960 86969 := from_sparse (skip_interval (n:=9) (w:=0x80d8080a04098080610) (by decide +kernel))
private theorem s86969x0_1 : Sum (candidate 86969) 1 140 (-616) := checked (by decide +kernel)
private theorem p86969x0_1 : Sum (page 86969) 0 32 10600 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86969x1_2 : Sum (page 86969) 32 32 (-8518) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86969x2_3 : Sum (page 86969) 64 16 (-4405) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86969x1_3 : Sum (page 86969) 32 48 (-12923) := join (a:=32) (n:=32) (m:=16) (z:=(-8518)) (w:=(-4405)) p86969x1_2 p86969x2_3
private theorem p86969x0_3 : Sum (page 86969) 0 80 (-2323) := join (a:=0) (n:=32) (m:=48) (z:=10600) (w:=(-12923)) p86969x0_1 p86969x1_3
private theorem r86969 : Mixed 86969 86970 := rect_one (certify (K:=140) (blocks:=80) (s:=(-616)) (t:=(-2323)) (by decide +kernel) s86969x0_1 p86969x0_3 (by decide +kernel))
private theorem g86969 : Mixed 86970 86981 := from_sparse (skip_interval (n:=11) (w:=0x100602059003202018103a02) (by decide +kernel))
private theorem s86981x0_1 : Sum (candidate 86981) 1 140 (-603) := checked (by decide +kernel)
private theorem p86981x0_1 : Sum (page 86981) 0 32 10546 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86981x1_2 : Sum (page 86981) 32 32 (-8479) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86981x2_3 : Sum (page 86981) 64 16 (-4403) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86981x1_3 : Sum (page 86981) 32 48 (-12882) := join (a:=32) (n:=32) (m:=16) (z:=(-8479)) (w:=(-4403)) p86981x1_2 p86981x2_3
private theorem p86981x0_3 : Sum (page 86981) 0 80 (-2336) := join (a:=0) (n:=32) (m:=48) (z:=10546) (w:=(-12882)) p86981x0_1 p86981x1_3
private theorem r86981 : Mixed 86981 86982 := rect_one (certify (K:=140) (blocks:=80) (s:=(-603)) (t:=(-2336)) (by decide +kernel) s86981x0_1 p86981x0_3 (by decide +kernel))
private theorem g86981 : Mixed 86982 86993 := from_sparse (skip_interval (n:=11) (w:=0x400602038104a02048201a02) (by decide +kernel))
private theorem s86993x0_1 : Sum (candidate 86993) 1 140 (-577) := checked (by decide +kernel)
private theorem p86993x0_1 : Sum (page 86993) 0 32 10519 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86993x1_2 : Sum (page 86993) 32 32 (-8472) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86993x2_3 : Sum (page 86993) 64 16 (-4409) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86993x1_3 : Sum (page 86993) 32 48 (-12881) := join (a:=32) (n:=32) (m:=16) (z:=(-8472)) (w:=(-4409)) p86993x1_2 p86993x2_3
private theorem p86993x0_3 : Sum (page 86993) 0 80 (-2362) := join (a:=0) (n:=32) (m:=48) (z:=10519) (w:=(-12881)) p86993x0_1 p86993x1_3
private theorem r86993 : Mixed 86993 86994 := rect_one (certify (K:=140) (blocks:=80) (s:=(-577)) (t:=(-2362)) (by decide +kernel) s86993x0_1 p86993x0_3 (by decide +kernel))
private theorem g86993 : Mixed 86994 87011 := from_sparse (skip_interval (n:=17) (w:=0x2018814e0202810120278820f202018100a02) (by decide +kernel))
private theorem s87011x0_1 : Sum (candidate 87011) 1 140 (-537) := checked (by decide +kernel)
private theorem p87011x0_1 : Sum (page 87011) 0 32 10528 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87011x1_2 : Sum (page 87011) 32 32 (-8499) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87011x2_3 : Sum (page 87011) 64 16 (-4431) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87011x1_3 : Sum (page 87011) 32 48 (-12930) := join (a:=32) (n:=32) (m:=16) (z:=(-8499)) (w:=(-4431)) p87011x1_2 p87011x2_3
private theorem p87011x0_3 : Sum (page 87011) 0 80 (-2402) := join (a:=0) (n:=32) (m:=48) (z:=10528) (w:=(-12930)) p87011x0_1 p87011x1_3
private theorem r87011 : Mixed 87011 87012 := rect_one (certify (K:=140) (blocks:=80) (s:=(-537)) (t:=(-2402)) (by decide +kernel) s87011x0_1 p87011x0_3 (by decide +kernel))
private theorem g87011 : Mixed 87012 87013 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s87013x0_1 : Sum (candidate 87013) 1 140 (-560) := checked (by decide +kernel)
private theorem p87013x0_1 : Sum (page 87013) 0 32 10552 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87013x1_2 : Sum (page 87013) 32 32 (-8516) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87013x2_3 : Sum (page 87013) 64 16 (-4415) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87013x1_3 : Sum (page 87013) 32 48 (-12931) := join (a:=32) (n:=32) (m:=16) (z:=(-8516)) (w:=(-4415)) p87013x1_2 p87013x2_3
private theorem p87013x0_3 : Sum (page 87013) 0 80 (-2379) := join (a:=0) (n:=32) (m:=48) (z:=10552) (w:=(-12931)) p87013x0_1 p87013x1_3
private theorem r87013 : Mixed 87013 87014 := rect_one (certify (K:=140) (blocks:=80) (s:=(-560)) (t:=(-2379)) (by decide +kernel) s87013x0_1 p87013x0_3 (by decide +kernel))
private theorem g87013 : Mixed 87014 87037 := from_sparse (skip_interval (n:=23) (w:=0x100a02018200e020e81006020c84022020d8115a02038200602) (by decide +kernel))
private theorem s87037x0_1 : Sum (candidate 87037) 1 140 (-548) := checked (by decide +kernel)
private theorem p87037x0_1 : Sum (page 87037) 0 32 10550 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87037x1_2 : Sum (page 87037) 32 32 (-8530) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87037x2_3 : Sum (page 87037) 64 16 (-4411) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87037x1_3 : Sum (page 87037) 32 48 (-12941) := join (a:=32) (n:=32) (m:=16) (z:=(-8530)) (w:=(-4411)) p87037x1_2 p87037x2_3
private theorem p87037x0_3 : Sum (page 87037) 0 80 (-2391) := join (a:=0) (n:=32) (m:=48) (z:=10550) (w:=(-12941)) p87037x0_1 p87037x1_3
private theorem r87037 : Mixed 87037 87038 := rect_one (certify (K:=140) (blocks:=80) (s:=(-548)) (t:=(-2391)) (by decide +kernel) s87037x0_1 p87037x0_3 (by decide +kernel))
private theorem g87037 : Mixed 87038 87041 := from_sparse (skip_interval (n:=3) (w:=0x1541202) (by decide +kernel))
private theorem s87041x0_1 : Sum (candidate 87041) 1 140 (-548) := checked (by decide +kernel)
private theorem p87041x0_1 : Sum (page 87041) 0 32 10554 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87041x1_2 : Sum (page 87041) 32 32 (-8531) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87041x2_3 : Sum (page 87041) 64 16 (-4414) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87041x1_3 : Sum (page 87041) 32 48 (-12945) := join (a:=32) (n:=32) (m:=16) (z:=(-8531)) (w:=(-4414)) p87041x1_2 p87041x2_3
private theorem p87041x0_3 : Sum (page 87041) 0 80 (-2391) := join (a:=0) (n:=32) (m:=48) (z:=10554) (w:=(-12945)) p87041x0_1 p87041x1_3
private theorem r87041 : Mixed 87041 87042 := rect_one (certify (K:=140) (blocks:=80) (s:=(-548)) (t:=(-2391)) (by decide +kernel) s87041x0_1 p87041x0_3 (by decide +kernel))
private theorem g87041 : Mixed 87042 87049 := from_sparse (skip_interval (n:=7) (w:=0x207a02018101602) (by decide +kernel))
private theorem s87049x0_1 : Sum (candidate 87049) 1 140 (-571) := checked (by decide +kernel)
private theorem p87049x0_1 : Sum (page 87049) 0 32 10564 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87049x1_2 : Sum (page 87049) 32 32 (-8525) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87049x2_3 : Sum (page 87049) 64 16 (-4407) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87049x1_3 : Sum (page 87049) 32 48 (-12932) := join (a:=32) (n:=32) (m:=16) (z:=(-8525)) (w:=(-4407)) p87049x1_2 p87049x2_3
private theorem p87049x0_3 : Sum (page 87049) 0 80 (-2368) := join (a:=0) (n:=32) (m:=48) (z:=10564) (w:=(-12932)) p87049x0_1 p87049x1_3
private theorem r87049 : Mixed 87049 87050 := rect_one (certify (K:=140) (blocks:=80) (s:=(-571)) (t:=(-2368)) (by decide +kernel) s87049x0_1 p87049x0_3 (by decide +kernel))
private theorem g87049 : Mixed 87050 87071 := from_sparse (skip_interval (n:=21) (w:=0x201810a602028200602068100e02048400a02838100602) (by decide +kernel))
private theorem s87071x0_1 : Sum (candidate 87071) 1 140 (-493) := checked (by decide +kernel)
private theorem p87071x0_1 : Sum (page 87071) 0 32 10550 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87071x1_2 : Sum (page 87071) 32 32 (-8568) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87071x2_3 : Sum (page 87071) 64 16 (-4428) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87071x1_3 : Sum (page 87071) 32 48 (-12996) := join (a:=32) (n:=32) (m:=16) (z:=(-8568)) (w:=(-4428)) p87071x1_2 p87071x2_3
private theorem p87071x0_3 : Sum (page 87071) 0 80 (-2446) := join (a:=0) (n:=32) (m:=48) (z:=10550) (w:=(-12996)) p87071x0_1 p87071x1_3
private theorem r87071 : Mixed 87071 87072 := rect_one (certify (K:=140) (blocks:=80) (s:=(-493)) (t:=(-2446)) (by decide +kernel) s87071x0_1 p87071x0_3 (by decide +kernel))
private theorem g87071 : Mixed 87072 87083 := from_sparse (skip_interval (n:=11) (w:=0x806080f8082604288086220) (by decide +kernel))
private theorem s87083x0_1 : Sum (candidate 87083) 1 140 (-512) := checked (by decide +kernel)
private theorem p87083x0_1 : Sum (page 87083) 0 32 10592 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87083x1_2 : Sum (page 87083) 32 32 (-8571) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87083x2_3 : Sum (page 87083) 64 16 (-4448) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87083x1_3 : Sum (page 87083) 32 48 (-13019) := join (a:=32) (n:=32) (m:=16) (z:=(-8571)) (w:=(-4448)) p87083x1_2 p87083x2_3
private theorem p87083x0_3 : Sum (page 87083) 0 80 (-2427) := join (a:=0) (n:=32) (m:=48) (z:=10592) (w:=(-13019)) p87083x0_1 p87083x1_3
private theorem r87083 : Mixed 87083 87084 := rect_one (certify (K:=140) (blocks:=80) (s:=(-512)) (t:=(-2427)) (by decide +kernel) s87083x0_1 p87083x0_3 (by decide +kernel))
private theorem g87083 : Mixed 87084 87103 := from_sparse (skip_interval (n:=19) (w:=0x80e0401809f608028081204088089210018080a04) (by decide +kernel))
private theorem s87103x0_1 : Sum (candidate 87103) 1 140 (-495) := checked (by decide +kernel)
private theorem p87103x0_1 : Sum (page 87103) 0 32 10562 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87103x1_2 : Sum (page 87103) 32 32 (-8570) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87103x2_3 : Sum (page 87103) 64 16 (-4436) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87103x1_3 : Sum (page 87103) 32 48 (-13006) := join (a:=32) (n:=32) (m:=16) (z:=(-8570)) (w:=(-4436)) p87103x1_2 p87103x2_3
private theorem p87103x0_3 : Sum (page 87103) 0 80 (-2444) := join (a:=0) (n:=32) (m:=48) (z:=10562) (w:=(-13006)) p87103x0_1 p87103x1_3
private theorem r87103 : Mixed 87103 87104 := rect_one (certify (K:=140) (blocks:=80) (s:=(-495)) (t:=(-2444)) (by decide +kernel) s87103x0_1 p87103x0_3 (by decide +kernel))
private theorem g87103 : Mixed 87104 87107 := from_sparse (skip_interval (n:=3) (w:=0x80640) (by decide +kernel))
private theorem s87107x0_1 : Sum (candidate 87107) 1 140 (-511) := checked (by decide +kernel)
private theorem p87107x0_1 : Sum (page 87107) 0 32 10561 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87107x1_2 : Sum (page 87107) 32 32 (-8570) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87107x2_3 : Sum (page 87107) 64 16 (-4419) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87107x1_3 : Sum (page 87107) 32 48 (-12989) := join (a:=32) (n:=32) (m:=16) (z:=(-8570)) (w:=(-4419)) p87107x1_2 p87107x2_3
private theorem p87107x0_3 : Sum (page 87107) 0 80 (-2428) := join (a:=0) (n:=32) (m:=48) (z:=10561) (w:=(-12989)) p87107x0_1 p87107x1_3
private theorem r87107 : Mixed 87107 87108 := rect_one (certify (K:=140) (blocks:=80) (s:=(-511)) (t:=(-2428)) (by decide +kernel) s87107x0_1 p87107x0_3 (by decide +kernel))
private theorem g87107 : Mixed 87108 87119 := from_sparse (skip_interval (n:=11) (w:=0x80604028081a08048081604) (by decide +kernel))
private theorem s87119x0_1 : Sum (candidate 87119) 1 140 (-558) := checked (by decide +kernel)
private theorem p87119x0_1 : Sum (page 87119) 0 32 10577 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87119x1_2 : Sum (page 87119) 32 32 (-8543) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87119x2_3 : Sum (page 87119) 64 16 (-4415) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87119x1_3 : Sum (page 87119) 32 48 (-12958) := join (a:=32) (n:=32) (m:=16) (z:=(-8543)) (w:=(-4415)) p87119x1_2 p87119x2_3
private theorem p87119x0_3 : Sum (page 87119) 0 80 (-2381) := join (a:=0) (n:=32) (m:=48) (z:=10577) (w:=(-12958)) p87119x0_1 p87119x1_3
private theorem r87119 : Mixed 87119 87120 := rect_one (certify (K:=140) (blocks:=80) (s:=(-558)) (t:=(-2381)) (by decide +kernel) s87119x0_1 p87119x0_3 (by decide +kernel))
private theorem g87119 : Mixed 87120 87121 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s87121x0_1 : Sum (candidate 87121) 1 140 (-554) := checked (by decide +kernel)
private theorem p87121x0_1 : Sum (page 87121) 0 32 10586 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87121x1_2 : Sum (page 87121) 32 32 (-8547) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87121x2_3 : Sum (page 87121) 64 16 (-4424) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87121x1_3 : Sum (page 87121) 32 48 (-12971) := join (a:=32) (n:=32) (m:=16) (z:=(-8547)) (w:=(-4424)) p87121x1_2 p87121x2_3
private theorem p87121x0_3 : Sum (page 87121) 0 80 (-2385) := join (a:=0) (n:=32) (m:=48) (z:=10586) (w:=(-12971)) p87121x0_1 p87121x1_3
private theorem r87121 : Mixed 87121 87122 := rect_one (certify (K:=140) (blocks:=80) (s:=(-554)) (t:=(-2385)) (by decide +kernel) s87121x0_1 p87121x0_3 (by decide +kernel))
private theorem g87121 : Mixed 87122 87133 := from_sparse (skip_interval (n:=11) (w:=0x1016020d8212e023e8100602) (by decide +kernel))
private theorem s87133x0_1 : Sum (candidate 87133) 1 140 (-537) := checked (by decide +kernel)
private theorem p87133x0_1 : Sum (page 87133) 0 32 10573 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87133x1_2 : Sum (page 87133) 32 32 (-8565) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87133x2_3 : Sum (page 87133) 64 16 (-4410) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87133x1_3 : Sum (page 87133) 32 48 (-12975) := join (a:=32) (n:=32) (m:=16) (z:=(-8565)) (w:=(-4410)) p87133x1_2 p87133x2_3
private theorem p87133x0_3 : Sum (page 87133) 0 80 (-2402) := join (a:=0) (n:=32) (m:=48) (z:=10573) (w:=(-12975)) p87133x0_1 p87133x1_3
private theorem r87133 : Mixed 87133 87134 := rect_one (certify (K:=140) (blocks:=80) (s:=(-537)) (t:=(-2402)) (by decide +kernel) s87133x0_1 p87133x0_3 (by decide +kernel))
private theorem g87133 : Mixed 87134 87149 := from_sparse (skip_interval (n:=15) (w:=0x101202028200e02018101a02278800602) (by decide +kernel))
private theorem s87149x0_1 : Sum (candidate 87149) 1 140 (-542) := checked (by decide +kernel)
private theorem p87149x0_1 : Sum (page 87149) 0 32 10572 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87149x1_2 : Sum (page 87149) 32 32 (-8544) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87149x2_3 : Sum (page 87149) 64 16 (-4425) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87149x1_3 : Sum (page 87149) 32 48 (-12969) := join (a:=32) (n:=32) (m:=16) (z:=(-8544)) (w:=(-4425)) p87149x1_2 p87149x2_3
private theorem p87149x0_3 : Sum (page 87149) 0 80 (-2397) := join (a:=0) (n:=32) (m:=48) (z:=10572) (w:=(-12969)) p87149x0_1 p87149x1_3
private theorem r87149 : Mixed 87149 87150 := rect_one (certify (K:=140) (blocks:=80) (s:=(-542)) (t:=(-2397)) (by decide +kernel) s87149x0_1 p87149x0_3 (by decide +kernel))
private theorem g87149 : Mixed 87150 87151 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s87151x0_1 : Sum (candidate 87151) 1 140 (-527) := checked (by decide +kernel)
private theorem p87151x0_1 : Sum (page 87151) 0 32 10566 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87151x1_2 : Sum (page 87151) 32 32 (-8565) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87151x2_3 : Sum (page 87151) 64 16 (-4413) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87151x1_3 : Sum (page 87151) 32 48 (-12978) := join (a:=32) (n:=32) (m:=16) (z:=(-8565)) (w:=(-4413)) p87151x1_2 p87151x2_3
private theorem p87151x0_3 : Sum (page 87151) 0 80 (-2412) := join (a:=0) (n:=32) (m:=48) (z:=10566) (w:=(-12978)) p87151x0_1 p87151x1_3
private theorem r87151 : Mixed 87151 87152 := rect_one (certify (K:=140) (blocks:=80) (s:=(-527)) (t:=(-2412)) (by decide +kernel) s87151x0_1 p87151x0_3 (by decide +kernel))
private theorem g87151 : Mixed 87152 87179 := from_sparse (skip_interval (n:=27) (w:=0x806080c8096604018087a80218081204328085608018080e04028080610) (by decide +kernel))
private theorem s87179x0_1 : Sum (candidate 87179) 1 140 (-549) := checked (by decide +kernel)
private theorem p87179x0_1 : Sum (page 87179) 0 32 10570 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87179x1_2 : Sum (page 87179) 32 32 (-8550) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87179x2_3 : Sum (page 87179) 64 16 (-4410) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87179x1_3 : Sum (page 87179) 32 48 (-12960) := join (a:=32) (n:=32) (m:=16) (z:=(-8550)) (w:=(-4410)) p87179x1_2 p87179x2_3
private theorem p87179x0_3 : Sum (page 87179) 0 80 (-2390) := join (a:=0) (n:=32) (m:=48) (z:=10570) (w:=(-12960)) p87179x0_1 p87179x1_3
private theorem r87179 : Mixed 87179 87180 := rect_one (certify (K:=140) (blocks:=80) (s:=(-549)) (t:=(-2390)) (by decide +kernel) s87179x0_1 p87179x0_3 (by decide +kernel))
private theorem g87179 : Mixed 87180 87181 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s87181x0_1 : Sum (candidate 87181) 1 140 (-549) := checked (by decide +kernel)
private theorem p87181x0_1 : Sum (page 87181) 0 32 10559 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87181x1_2 : Sum (page 87181) 32 32 (-8554) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87181x2_3 : Sum (page 87181) 64 16 (-4395) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87181x1_3 : Sum (page 87181) 32 48 (-12949) := join (a:=32) (n:=32) (m:=16) (z:=(-8554)) (w:=(-4395)) p87181x1_2 p87181x2_3
private theorem p87181x0_3 : Sum (page 87181) 0 80 (-2390) := join (a:=0) (n:=32) (m:=48) (z:=10559) (w:=(-12949)) p87181x0_1 p87181x1_3
private theorem r87181 : Mixed 87181 87182 := rect_one (certify (K:=140) (blocks:=80) (s:=(-549)) (t:=(-2390)) (by decide +kernel) s87181x0_1 p87181x0_3 (by decide +kernel))
private theorem g87181 : Mixed 87182 87187 := from_sparse (skip_interval (n:=5) (w:=0x2028403602) (by decide +kernel))
private theorem s87187x0_1 : Sum (candidate 87187) 1 140 (-541) := checked (by decide +kernel)
private theorem p87187x0_1 : Sum (page 87187) 0 32 10546 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87187x1_2 : Sum (page 87187) 32 32 (-8545) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87187x2_3 : Sum (page 87187) 64 16 (-4399) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87187x1_3 : Sum (page 87187) 32 48 (-12944) := join (a:=32) (n:=32) (m:=16) (z:=(-8545)) (w:=(-4399)) p87187x1_2 p87187x2_3
private theorem p87187x0_3 : Sum (page 87187) 0 80 (-2398) := join (a:=0) (n:=32) (m:=48) (z:=10546) (w:=(-12944)) p87187x0_1 p87187x1_3
private theorem r87187 : Mixed 87187 87188 := rect_one (certify (K:=140) (blocks:=80) (s:=(-541)) (t:=(-2398)) (by decide +kernel) s87187x0_1 p87187x0_3 (by decide +kernel))
private theorem g87187 : Mixed 87188 87211 := from_sparse (skip_interval (n:=23) (w:=0x84a08018080a040e8081220038081604018082208068080604) (by decide +kernel))
private theorem s87211x0_1 : Sum (candidate 87211) 1 139 (-514) := checked (by decide +kernel)
private theorem p87211x0_1 : Sum (page 87211) 0 32 10488 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87211x1_2 : Sum (page 87211) 32 32 (-8480) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87211x2_3 : Sum (page 87211) 64 16 (-4412) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87211x1_3 : Sum (page 87211) 32 48 (-12892) := join (a:=32) (n:=32) (m:=16) (z:=(-8480)) (w:=(-4412)) p87211x1_2 p87211x2_3
private theorem p87211x0_3 : Sum (page 87211) 0 80 (-2404) := join (a:=0) (n:=32) (m:=48) (z:=10488) (w:=(-12892)) p87211x0_1 p87211x1_3
private theorem r87211 : Mixed 87211 87212 := rect_one (certify (K:=139) (blocks:=80) (s:=(-514)) (t:=(-2404)) (by decide +kernel) s87211x0_1 p87211x0_3 (by decide +kernel))
private theorem g87211 : Mixed 87212 87221 := from_sparse (skip_interval (n:=9) (w:=0x4048081a10028080604) (by decide +kernel))
private theorem s87221x0_1 : Sum (candidate 87221) 1 139 (-503) := checked (by decide +kernel)
private theorem p87221x0_1 : Sum (page 87221) 0 32 10497 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87221x1_2 : Sum (page 87221) 32 32 (-8501) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87221x2_3 : Sum (page 87221) 64 16 (-4411) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87221x1_3 : Sum (page 87221) 32 48 (-12912) := join (a:=32) (n:=32) (m:=16) (z:=(-8501)) (w:=(-4411)) p87221x1_2 p87221x2_3
private theorem p87221x0_3 : Sum (page 87221) 0 80 (-2415) := join (a:=0) (n:=32) (m:=48) (z:=10497) (w:=(-12912)) p87221x0_1 p87221x1_3
private theorem r87221 : Mixed 87221 87222 := rect_one (certify (K:=139) (blocks:=80) (s:=(-503)) (t:=(-2415)) (by decide +kernel) s87221x0_1 p87221x0_3 (by decide +kernel))
private theorem g87221 : Mixed 87222 87223 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s87223x0_1 : Sum (candidate 87223) 1 139 (-516) := checked (by decide +kernel)
private theorem p87223x0_1 : Sum (page 87223) 0 32 10506 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87223x1_2 : Sum (page 87223) 32 32 (-8496) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87223x2_3 : Sum (page 87223) 64 16 (-4412) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87223x1_3 : Sum (page 87223) 32 48 (-12908) := join (a:=32) (n:=32) (m:=16) (z:=(-8496)) (w:=(-4412)) p87223x1_2 p87223x2_3
private theorem p87223x0_3 : Sum (page 87223) 0 80 (-2402) := join (a:=0) (n:=32) (m:=48) (z:=10506) (w:=(-12908)) p87223x0_1 p87223x1_3
private theorem r87223 : Mixed 87223 87224 := rect_one (certify (K:=139) (blocks:=80) (s:=(-516)) (t:=(-2402)) (by decide +kernel) s87223x0_1 p87223x0_3 (by decide +kernel))
private theorem g87223 : Mixed 87224 87251 := from_sparse (skip_interval (n:=27) (w:=0x80610158080a04018080e080b809e60402808a640018082604038080608) (by decide +kernel))
private theorem s87251x0_1 : Sum (candidate 87251) 1 139 (-575) := checked (by decide +kernel)
private theorem p87251x0_1 : Sum (page 87251) 0 32 10550 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87251x1_2 : Sum (page 87251) 32 32 (-8450) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87251x2_3 : Sum (page 87251) 64 16 (-4443) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87251x1_3 : Sum (page 87251) 32 48 (-12893) := join (a:=32) (n:=32) (m:=16) (z:=(-8450)) (w:=(-4443)) p87251x1_2 p87251x2_3
private theorem p87251x0_3 : Sum (page 87251) 0 80 (-2343) := join (a:=0) (n:=32) (m:=48) (z:=10550) (w:=(-12893)) p87251x0_1 p87251x1_3
private theorem r87251 : Mixed 87251 87252 := rect_one (certify (K:=139) (blocks:=80) (s:=(-575)) (t:=(-2343)) (by decide +kernel) s87251x0_1 p87251x0_3 (by decide +kernel))
private theorem g87251 : Mixed 87252 87253 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s87253x0_1 : Sum (candidate 87253) 1 139 (-565) := checked (by decide +kernel)
private theorem p87253x0_1 : Sum (page 87253) 0 32 10539 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87253x1_2 : Sum (page 87253) 32 32 (-8453) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87253x2_3 : Sum (page 87253) 64 16 (-4439) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87253x1_3 : Sum (page 87253) 32 48 (-12892) := join (a:=32) (n:=32) (m:=16) (z:=(-8453)) (w:=(-4439)) p87253x1_2 p87253x2_3
private theorem p87253x0_3 : Sum (page 87253) 0 80 (-2353) := join (a:=0) (n:=32) (m:=48) (z:=10539) (w:=(-12892)) p87253x0_1 p87253x1_3
private theorem r87253 : Mixed 87253 87254 := rect_one (certify (K:=139) (blocks:=80) (s:=(-565)) (t:=(-2353)) (by decide +kernel) s87253x0_1 p87253x0_3 (by decide +kernel))
private theorem g87253 : Mixed 87254 87257 := from_sparse (skip_interval (n:=3) (w:=0x201202) (by decide +kernel))
private theorem s87257x0_1 : Sum (candidate 87257) 1 139 (-587) := checked (by decide +kernel)
private theorem p87257x0_1 : Sum (page 87257) 0 32 10558 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87257x1_2 : Sum (page 87257) 32 32 (-8449) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87257x2_3 : Sum (page 87257) 64 16 (-4440) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87257x1_3 : Sum (page 87257) 32 48 (-12889) := join (a:=32) (n:=32) (m:=16) (z:=(-8449)) (w:=(-4440)) p87257x1_2 p87257x2_3
private theorem p87257x0_3 : Sum (page 87257) 0 80 (-2331) := join (a:=0) (n:=32) (m:=48) (z:=10558) (w:=(-12889)) p87257x0_1 p87257x1_3
private theorem r87257 : Mixed 87257 87258 := rect_one (certify (K:=139) (blocks:=80) (s:=(-587)) (t:=(-2331)) (by decide +kernel) s87257x0_1 p87257x0_3 (by decide +kernel))
private theorem g87257 : Mixed 87258 87277 := from_sparse (skip_interval (n:=19) (w:=0x103202048218a02188100602028801602018108e02) (by decide +kernel))
private theorem s87277x0_1 : Sum (candidate 87277) 1 139 (-569) := checked (by decide +kernel)
private theorem p87277x0_1 : Sum (page 87277) 0 32 10549 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87277x1_2 : Sum (page 87277) 32 32 (-8466) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87277x2_3 : Sum (page 87277) 64 16 (-4432) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87277x1_3 : Sum (page 87277) 32 48 (-12898) := join (a:=32) (n:=32) (m:=16) (z:=(-8466)) (w:=(-4432)) p87277x1_2 p87277x2_3
private theorem p87277x0_3 : Sum (page 87277) 0 80 (-2349) := join (a:=0) (n:=32) (m:=48) (z:=10549) (w:=(-12898)) p87277x0_1 p87277x1_3
private theorem r87277 : Mixed 87277 87278 := rect_one (certify (K:=139) (blocks:=80) (s:=(-569)) (t:=(-2349)) (by decide +kernel) s87277x0_1 p87277x0_3 (by decide +kernel))
private theorem g87277 : Mixed 87278 87281 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s87281x0_1 : Sum (candidate 87281) 1 139 (-552) := checked (by decide +kernel)
private theorem p87281x0_1 : Sum (page 87281) 0 32 10548 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87281x1_2 : Sum (page 87281) 32 32 (-8459) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87281x2_3 : Sum (page 87281) 64 16 (-4455) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87281x1_3 : Sum (page 87281) 32 48 (-12914) := join (a:=32) (n:=32) (m:=16) (z:=(-8459)) (w:=(-4455)) p87281x1_2 p87281x2_3
private theorem p87281x0_3 : Sum (page 87281) 0 80 (-2366) := join (a:=0) (n:=32) (m:=48) (z:=10548) (w:=(-12914)) p87281x0_1 p87281x1_3
private theorem r87281 : Mixed 87281 87282 := rect_one (certify (K:=139) (blocks:=80) (s:=(-552)) (t:=(-2366)) (by decide +kernel) s87281x0_1 p87281x0_3 (by decide +kernel))
private theorem g87281 : Mixed 87282 87293 := from_sparse (skip_interval (n:=11) (w:=0x103602148217e02018100e02) (by decide +kernel))
private theorem s87293x0_1 : Sum (candidate 87293) 1 139 (-553) := checked (by decide +kernel)
private theorem p87293x0_1 : Sum (page 87293) 0 32 10567 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87293x1_2 : Sum (page 87293) 32 32 (-8479) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87293x2_3 : Sum (page 87293) 64 16 (-4453) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87293x1_3 : Sum (page 87293) 32 48 (-12932) := join (a:=32) (n:=32) (m:=16) (z:=(-8479)) (w:=(-4453)) p87293x1_2 p87293x2_3
private theorem p87293x0_3 : Sum (page 87293) 0 80 (-2365) := join (a:=0) (n:=32) (m:=48) (z:=10567) (w:=(-12932)) p87293x0_1 p87293x1_3
private theorem r87293 : Mixed 87293 87294 := rect_one (certify (K:=139) (blocks:=80) (s:=(-553)) (t:=(-2365)) (by decide +kernel) s87293x0_1 p87293x0_3 (by decide +kernel))
private theorem g87293 : Mixed 87294 87299 := from_sparse (skip_interval (n:=5) (w:=0x201c000a02) (by decide +kernel))
private theorem s87299x0_1 : Sum (candidate 87299) 1 139 (-549) := checked (by decide +kernel)
private theorem p87299x0_1 : Sum (page 87299) 0 32 10560 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87299x1_2 : Sum (page 87299) 32 32 (-8472) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87299x2_3 : Sum (page 87299) 64 16 (-4457) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87299x1_3 : Sum (page 87299) 32 48 (-12929) := join (a:=32) (n:=32) (m:=16) (z:=(-8472)) (w:=(-4457)) p87299x1_2 p87299x2_3
private theorem p87299x0_3 : Sum (page 87299) 0 80 (-2369) := join (a:=0) (n:=32) (m:=48) (z:=10560) (w:=(-12929)) p87299x0_1 p87299x1_3
private theorem r87299 : Mixed 87299 87300 := rect_one (certify (K:=139) (blocks:=80) (s:=(-549)) (t:=(-2369)) (by decide +kernel) s87299x0_1 p87299x0_3 (by decide +kernel))
private theorem g87299 : Mixed 87300 87313 := from_sparse (skip_interval (n:=13) (w:=0x10038081204058080a08018088604) (by decide +kernel))
private theorem s87313x0_1 : Sum (candidate 87313) 1 139 (-523) := checked (by decide +kernel)
private theorem p87313x0_1 : Sum (page 87313) 0 32 10531 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87313x1_2 : Sum (page 87313) 32 32 (-8450) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87313x2_3 : Sum (page 87313) 64 16 (-4476) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87313x1_3 : Sum (page 87313) 32 48 (-12926) := join (a:=32) (n:=32) (m:=16) (z:=(-8450)) (w:=(-4476)) p87313x1_2 p87313x2_3
private theorem p87313x0_3 : Sum (page 87313) 0 80 (-2395) := join (a:=0) (n:=32) (m:=48) (z:=10531) (w:=(-12926)) p87313x0_1 p87313x1_3
private theorem r87313 : Mixed 87313 87314 := rect_one (certify (K:=139) (blocks:=80) (s:=(-523)) (t:=(-2395)) (by decide +kernel) s87313x0_1 p87313x0_3 (by decide +kernel))
private theorem g87313 : Mixed 87314 87317 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s87317x0_1 : Sum (candidate 87317) 1 139 (-500) := checked (by decide +kernel)
private theorem p87317x0_1 : Sum (page 87317) 0 32 10535 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87317x1_2 : Sum (page 87317) 32 32 (-8471) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87317x2_3 : Sum (page 87317) 64 16 (-4482) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87317x1_3 : Sum (page 87317) 32 48 (-12953) := join (a:=32) (n:=32) (m:=16) (z:=(-8471)) (w:=(-4482)) p87317x1_2 p87317x2_3
private theorem p87317x0_3 : Sum (page 87317) 0 80 (-2418) := join (a:=0) (n:=32) (m:=48) (z:=10535) (w:=(-12953)) p87317x0_1 p87317x1_3
private theorem r87317 : Mixed 87317 87318 := rect_one (certify (K:=139) (blocks:=80) (s:=(-500)) (t:=(-2418)) (by decide +kernel) s87317x0_1 p87317x0_3 (by decide +kernel))
private theorem g87317 : Mixed 87318 87323 := from_sparse (skip_interval (n:=5) (w:=0x2018203a02) (by decide +kernel))
private theorem s87323x0_1 : Sum (candidate 87323) 1 139 (-486) := checked (by decide +kernel)
private theorem p87323x0_1 : Sum (page 87323) 0 32 10534 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87323x1_2 : Sum (page 87323) 32 32 (-8488) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87323x2_3 : Sum (page 87323) 64 16 (-4478) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87323x1_3 : Sum (page 87323) 32 48 (-12966) := join (a:=32) (n:=32) (m:=16) (z:=(-8488)) (w:=(-4478)) p87323x1_2 p87323x2_3
private theorem p87323x0_3 : Sum (page 87323) 0 80 (-2432) := join (a:=0) (n:=32) (m:=48) (z:=10534) (w:=(-12966)) p87323x0_1 p87323x1_3
private theorem r87323 : Mixed 87323 87324 := rect_one (certify (K:=139) (blocks:=80) (s:=(-486)) (t:=(-2432)) (by decide +kernel) s87323x0_1 p87323x0_3 (by decide +kernel))
private theorem g87323 : Mixed 87324 87337 := from_sparse (skip_interval (n:=13) (w:=0x80280806040b8081620048083204) (by decide +kernel))
private theorem s87337x0_1 : Sum (candidate 87337) 1 139 (-527) := checked (by decide +kernel)
private theorem p87337x0_1 : Sum (page 87337) 0 32 10559 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87337x1_2 : Sum (page 87337) 32 32 (-8463) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87337x2_3 : Sum (page 87337) 64 16 (-4487) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87337x1_3 : Sum (page 87337) 32 48 (-12950) := join (a:=32) (n:=32) (m:=16) (z:=(-8463)) (w:=(-4487)) p87337x1_2 p87337x2_3
private theorem p87337x0_3 : Sum (page 87337) 0 80 (-2391) := join (a:=0) (n:=32) (m:=48) (z:=10559) (w:=(-12950)) p87337x0_1 p87337x1_3
private theorem r87337 : Mixed 87337 87338 := rect_one (certify (K:=139) (blocks:=80) (s:=(-527)) (t:=(-2391)) (by decide +kernel) s87337x0_1 p87337x0_3 (by decide +kernel))
private theorem g87337 : Mixed 87338 87359 := from_sparse (skip_interval (n:=21) (w:=0x2018100a02038200602388101a020d8402602538100602) (by decide +kernel))
private theorem s87359x0_1 : Sum (candidate 87359) 1 139 (-530) := checked (by decide +kernel)
private theorem p87359x0_1 : Sum (page 87359) 0 32 10533 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87359x1_2 : Sum (page 87359) 32 32 (-8443) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87359x2_3 : Sum (page 87359) 64 16 (-4478) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87359x1_3 : Sum (page 87359) 32 48 (-12921) := join (a:=32) (n:=32) (m:=16) (z:=(-8443)) (w:=(-4478)) p87359x1_2 p87359x2_3
private theorem p87359x0_3 : Sum (page 87359) 0 80 (-2388) := join (a:=0) (n:=32) (m:=48) (z:=10533) (w:=(-12921)) p87359x0_1 p87359x1_3
private theorem r87359 : Mixed 87359 87360 := rect_one (certify (K:=139) (blocks:=80) (s:=(-530)) (t:=(-2388)) (by decide +kernel) s87359x0_1 p87359x0_3 (by decide +kernel))
private theorem g87359 : Mixed 87360 87383 := from_sparse (skip_interval (n:=23) (w:=0x812041d8082e10018081604148080608188080a04048098e40) (by decide +kernel))
private theorem s87383x0_1 : Sum (candidate 87383) 1 139 (-484) := checked (by decide +kernel)
private theorem p87383x0_1 : Sum (page 87383) 0 32 10515 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87383x1_2 : Sum (page 87383) 32 32 (-8475) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87383x2_3 : Sum (page 87383) 64 16 (-4474) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87383x1_3 : Sum (page 87383) 32 48 (-12949) := join (a:=32) (n:=32) (m:=16) (z:=(-8475)) (w:=(-4474)) p87383x1_2 p87383x2_3
private theorem p87383x0_3 : Sum (page 87383) 0 80 (-2434) := join (a:=0) (n:=32) (m:=48) (z:=10515) (w:=(-12949)) p87383x0_1 p87383x1_3
private theorem r87383 : Mixed 87383 87384 := rect_one (certify (K:=139) (blocks:=80) (s:=(-484)) (t:=(-2434)) (by decide +kernel) s87383x0_1 p87383x0_3 (by decide +kernel))
private theorem g87383 : Mixed 87384 87403 := from_sparse (skip_interval (n:=19) (w:=0x88e082880822040280806208c8083e04018080a08) (by decide +kernel))
private theorem s87403x0_1 : Sum (candidate 87403) 1 139 (-447) := checked (by decide +kernel)
private theorem p87403x0_1 : Sum (page 87403) 0 32 10564 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87403x1_2 : Sum (page 87403) 32 32 (-8554) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87403x2_3 : Sum (page 87403) 64 16 (-4481) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87403x1_3 : Sum (page 87403) 32 48 (-13035) := join (a:=32) (n:=32) (m:=16) (z:=(-8554)) (w:=(-4481)) p87403x1_2 p87403x2_3
private theorem p87403x0_3 : Sum (page 87403) 0 80 (-2471) := join (a:=0) (n:=32) (m:=48) (z:=10564) (w:=(-13035)) p87403x0_1 p87403x1_3
private theorem r87403 : Mixed 87403 87404 := rect_one (certify (K:=139) (blocks:=80) (s:=(-447)) (t:=(-2471)) (by decide +kernel) s87403x0_1 p87403x0_3 (by decide +kernel))
private theorem g87403 : Mixed 87404 87407 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s87407x0_1 : Sum (candidate 87407) 1 139 (-446) := checked (by decide +kernel)
private theorem p87407x0_1 : Sum (page 87407) 0 32 10563 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87407x1_2 : Sum (page 87407) 32 32 (-8550) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87407x2_3 : Sum (page 87407) 64 16 (-4485) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87407x1_3 : Sum (page 87407) 32 48 (-13035) := join (a:=32) (n:=32) (m:=16) (z:=(-8550)) (w:=(-4485)) p87407x1_2 p87407x2_3
private theorem p87407x0_3 : Sum (page 87407) 0 80 (-2472) := join (a:=0) (n:=32) (m:=48) (z:=10563) (w:=(-13035)) p87407x0_1 p87407x1_3
private theorem r87407 : Mixed 87407 87408 := rect_one (certify (K:=139) (blocks:=80) (s:=(-446)) (t:=(-2472)) (by decide +kernel) s87407x0_1 p87407x0_3 (by decide +kernel))
private theorem g87407 : Mixed 87408 87421 := from_sparse (skip_interval (n:=13) (w:=0x4098081208028087a04018080e10) (by decide +kernel))
private theorem s87421x0_1 : Sum (candidate 87421) 1 139 (-402) := checked (by decide +kernel)
private theorem p87421x0_1 : Sum (page 87421) 0 32 10509 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87421x1_2 : Sum (page 87421) 32 32 (-8534) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87421x2_3 : Sum (page 87421) 64 16 (-4491) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87421x1_3 : Sum (page 87421) 32 48 (-13025) := join (a:=32) (n:=32) (m:=16) (z:=(-8534)) (w:=(-4491)) p87421x1_2 p87421x2_3
private theorem p87421x0_3 : Sum (page 87421) 0 80 (-2516) := join (a:=0) (n:=32) (m:=48) (z:=10509) (w:=(-13025)) p87421x0_1 p87421x1_3
private theorem r87421 : Mixed 87421 87422 := rect_one (certify (K:=139) (blocks:=80) (s:=(-402)) (t:=(-2516)) (by decide +kernel) s87421x0_1 p87421x0_3 (by decide +kernel))
private theorem g87421 : Mixed 87422 87427 := from_sparse (skip_interval (n:=5) (w:=0x20ca000602) (by decide +kernel))
private theorem s87427x0_1 : Sum (candidate 87427) 1 139 (-400) := checked (by decide +kernel)
private theorem p87427x0_1 : Sum (page 87427) 0 32 10500 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87427x1_2 : Sum (page 87427) 32 32 (-8542) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87427x2_3 : Sum (page 87427) 64 16 (-4476) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87427x1_3 : Sum (page 87427) 32 48 (-13018) := join (a:=32) (n:=32) (m:=16) (z:=(-8542)) (w:=(-4476)) p87427x1_2 p87427x2_3
private theorem p87427x0_3 : Sum (page 87427) 0 80 (-2518) := join (a:=0) (n:=32) (m:=48) (z:=10500) (w:=(-13018)) p87427x0_1 p87427x1_3
private theorem r87427 : Mixed 87427 87428 := rect_one (certify (K:=139) (blocks:=80) (s:=(-400)) (t:=(-2518)) (by decide +kernel) s87427x0_1 p87427x0_3 (by decide +kernel))
private theorem g87427 : Mixed 87428 87433 := from_sparse (skip_interval (n:=5) (w:=0x8088080604) (by decide +kernel))
private theorem h0_1 : Mixed 86861 86862 := r86861
private theorem h1_2 : Mixed 86862 86869 := g86861
private theorem h2_3 : Mixed 86869 86870 := r86869
private theorem h1_3 : Mixed 86862 86870 := mixed_join (b:=86869) h1_2 h2_3
private theorem h0_3 : Mixed 86861 86870 := mixed_join (b:=86862) h0_1 h1_3
private theorem h3_4 : Mixed 86870 86923 := g86869
private theorem h4_5 : Mixed 86923 86924 := r86923
private theorem h5_6 : Mixed 86924 86927 := g86923
private theorem h4_6 : Mixed 86923 86927 := mixed_join (b:=86924) h4_5 h5_6
private theorem h3_6 : Mixed 86870 86927 := mixed_join (b:=86923) h3_4 h4_6
private theorem h0_6 : Mixed 86861 86927 := mixed_join (b:=86870) h0_3 h3_6
private theorem h6_7 : Mixed 86927 86928 := r86927
private theorem h7_8 : Mixed 86928 86929 := g86927
private theorem h8_9 : Mixed 86929 86930 := r86929
private theorem h7_9 : Mixed 86928 86930 := mixed_join (b:=86929) h7_8 h8_9
private theorem h6_9 : Mixed 86927 86930 := mixed_join (b:=86928) h6_7 h7_9
private theorem h9_10 : Mixed 86930 86939 := g86929
private theorem h10_11 : Mixed 86939 86940 := r86939
private theorem h11_12 : Mixed 86940 86951 := g86939
private theorem h10_12 : Mixed 86939 86951 := mixed_join (b:=86940) h10_11 h11_12
private theorem h9_12 : Mixed 86930 86951 := mixed_join (b:=86939) h9_10 h10_12
private theorem h6_12 : Mixed 86927 86951 := mixed_join (b:=86930) h6_9 h9_12
private theorem h0_12 : Mixed 86861 86951 := mixed_join (b:=86927) h0_6 h6_12
private theorem h12_13 : Mixed 86951 86952 := r86951
private theorem h13_14 : Mixed 86952 86959 := g86951
private theorem h14_15 : Mixed 86959 86960 := r86959
private theorem h13_15 : Mixed 86952 86960 := mixed_join (b:=86959) h13_14 h14_15
private theorem h12_15 : Mixed 86951 86960 := mixed_join (b:=86952) h12_13 h13_15
private theorem h15_16 : Mixed 86960 86969 := g86959
private theorem h16_17 : Mixed 86969 86970 := r86969
private theorem h17_18 : Mixed 86970 86981 := g86969
private theorem h16_18 : Mixed 86969 86981 := mixed_join (b:=86970) h16_17 h17_18
private theorem h15_18 : Mixed 86960 86981 := mixed_join (b:=86969) h15_16 h16_18
private theorem h12_18 : Mixed 86951 86981 := mixed_join (b:=86960) h12_15 h15_18
private theorem h18_19 : Mixed 86981 86982 := r86981
private theorem h19_20 : Mixed 86982 86993 := g86981
private theorem h20_21 : Mixed 86993 86994 := r86993
private theorem h19_21 : Mixed 86982 86994 := mixed_join (b:=86993) h19_20 h20_21
private theorem h18_21 : Mixed 86981 86994 := mixed_join (b:=86982) h18_19 h19_21
private theorem h21_22 : Mixed 86994 87011 := g86993
private theorem h22_23 : Mixed 87011 87012 := r87011
private theorem h23_24 : Mixed 87012 87013 := g87011
private theorem h22_24 : Mixed 87011 87013 := mixed_join (b:=87012) h22_23 h23_24
private theorem h21_24 : Mixed 86994 87013 := mixed_join (b:=87011) h21_22 h22_24
private theorem h18_24 : Mixed 86981 87013 := mixed_join (b:=86994) h18_21 h21_24
private theorem h12_24 : Mixed 86951 87013 := mixed_join (b:=86981) h12_18 h18_24
private theorem h0_24 : Mixed 86861 87013 := mixed_join (b:=86951) h0_12 h12_24
private theorem h24_25 : Mixed 87013 87014 := r87013
private theorem h25_26 : Mixed 87014 87037 := g87013
private theorem h26_27 : Mixed 87037 87038 := r87037
private theorem h25_27 : Mixed 87014 87038 := mixed_join (b:=87037) h25_26 h26_27
private theorem h24_27 : Mixed 87013 87038 := mixed_join (b:=87014) h24_25 h25_27
private theorem h27_28 : Mixed 87038 87041 := g87037
private theorem h28_29 : Mixed 87041 87042 := r87041
private theorem h29_30 : Mixed 87042 87049 := g87041
private theorem h28_30 : Mixed 87041 87049 := mixed_join (b:=87042) h28_29 h29_30
private theorem h27_30 : Mixed 87038 87049 := mixed_join (b:=87041) h27_28 h28_30
private theorem h24_30 : Mixed 87013 87049 := mixed_join (b:=87038) h24_27 h27_30
private theorem h30_31 : Mixed 87049 87050 := r87049
private theorem h31_32 : Mixed 87050 87071 := g87049
private theorem h32_33 : Mixed 87071 87072 := r87071
private theorem h31_33 : Mixed 87050 87072 := mixed_join (b:=87071) h31_32 h32_33
private theorem h30_33 : Mixed 87049 87072 := mixed_join (b:=87050) h30_31 h31_33
private theorem h33_34 : Mixed 87072 87083 := g87071
private theorem h34_35 : Mixed 87083 87084 := r87083
private theorem h35_36 : Mixed 87084 87103 := g87083
private theorem h34_36 : Mixed 87083 87103 := mixed_join (b:=87084) h34_35 h35_36
private theorem h33_36 : Mixed 87072 87103 := mixed_join (b:=87083) h33_34 h34_36
private theorem h30_36 : Mixed 87049 87103 := mixed_join (b:=87072) h30_33 h33_36
private theorem h24_36 : Mixed 87013 87103 := mixed_join (b:=87049) h24_30 h30_36
private theorem h36_37 : Mixed 87103 87104 := r87103
private theorem h37_38 : Mixed 87104 87107 := g87103
private theorem h38_39 : Mixed 87107 87108 := r87107
private theorem h37_39 : Mixed 87104 87108 := mixed_join (b:=87107) h37_38 h38_39
private theorem h36_39 : Mixed 87103 87108 := mixed_join (b:=87104) h36_37 h37_39
private theorem h39_40 : Mixed 87108 87119 := g87107
private theorem h40_41 : Mixed 87119 87120 := r87119
private theorem h41_42 : Mixed 87120 87121 := g87119
private theorem h40_42 : Mixed 87119 87121 := mixed_join (b:=87120) h40_41 h41_42
private theorem h39_42 : Mixed 87108 87121 := mixed_join (b:=87119) h39_40 h40_42
private theorem h36_42 : Mixed 87103 87121 := mixed_join (b:=87108) h36_39 h39_42
private theorem h42_43 : Mixed 87121 87122 := r87121
private theorem h43_44 : Mixed 87122 87133 := g87121
private theorem h44_45 : Mixed 87133 87134 := r87133
private theorem h43_45 : Mixed 87122 87134 := mixed_join (b:=87133) h43_44 h44_45
private theorem h42_45 : Mixed 87121 87134 := mixed_join (b:=87122) h42_43 h43_45
private theorem h45_46 : Mixed 87134 87149 := g87133
private theorem h46_47 : Mixed 87149 87150 := r87149
private theorem h47_48 : Mixed 87150 87151 := g87149
private theorem h46_48 : Mixed 87149 87151 := mixed_join (b:=87150) h46_47 h47_48
private theorem h45_48 : Mixed 87134 87151 := mixed_join (b:=87149) h45_46 h46_48
private theorem h42_48 : Mixed 87121 87151 := mixed_join (b:=87134) h42_45 h45_48
private theorem h36_48 : Mixed 87103 87151 := mixed_join (b:=87121) h36_42 h42_48
private theorem h24_48 : Mixed 87013 87151 := mixed_join (b:=87103) h24_36 h36_48
private theorem h0_48 : Mixed 86861 87151 := mixed_join (b:=87013) h0_24 h24_48
private theorem h48_49 : Mixed 87151 87152 := r87151
private theorem h49_50 : Mixed 87152 87179 := g87151
private theorem h50_51 : Mixed 87179 87180 := r87179
private theorem h49_51 : Mixed 87152 87180 := mixed_join (b:=87179) h49_50 h50_51
private theorem h48_51 : Mixed 87151 87180 := mixed_join (b:=87152) h48_49 h49_51
private theorem h51_52 : Mixed 87180 87181 := g87179
private theorem h52_53 : Mixed 87181 87182 := r87181
private theorem h53_54 : Mixed 87182 87187 := g87181
private theorem h52_54 : Mixed 87181 87187 := mixed_join (b:=87182) h52_53 h53_54
private theorem h51_54 : Mixed 87180 87187 := mixed_join (b:=87181) h51_52 h52_54
private theorem h48_54 : Mixed 87151 87187 := mixed_join (b:=87180) h48_51 h51_54
private theorem h54_55 : Mixed 87187 87188 := r87187
private theorem h55_56 : Mixed 87188 87211 := g87187
private theorem h56_57 : Mixed 87211 87212 := r87211
private theorem h55_57 : Mixed 87188 87212 := mixed_join (b:=87211) h55_56 h56_57
private theorem h54_57 : Mixed 87187 87212 := mixed_join (b:=87188) h54_55 h55_57
private theorem h57_58 : Mixed 87212 87221 := g87211
private theorem h58_59 : Mixed 87221 87222 := r87221
private theorem h59_60 : Mixed 87222 87223 := g87221
private theorem h58_60 : Mixed 87221 87223 := mixed_join (b:=87222) h58_59 h59_60
private theorem h57_60 : Mixed 87212 87223 := mixed_join (b:=87221) h57_58 h58_60
private theorem h54_60 : Mixed 87187 87223 := mixed_join (b:=87212) h54_57 h57_60
private theorem h48_60 : Mixed 87151 87223 := mixed_join (b:=87187) h48_54 h54_60
private theorem h60_61 : Mixed 87223 87224 := r87223
private theorem h61_62 : Mixed 87224 87251 := g87223
private theorem h62_63 : Mixed 87251 87252 := r87251
private theorem h61_63 : Mixed 87224 87252 := mixed_join (b:=87251) h61_62 h62_63
private theorem h60_63 : Mixed 87223 87252 := mixed_join (b:=87224) h60_61 h61_63
private theorem h63_64 : Mixed 87252 87253 := g87251
private theorem h64_65 : Mixed 87253 87254 := r87253
private theorem h65_66 : Mixed 87254 87257 := g87253
private theorem h64_66 : Mixed 87253 87257 := mixed_join (b:=87254) h64_65 h65_66
private theorem h63_66 : Mixed 87252 87257 := mixed_join (b:=87253) h63_64 h64_66
private theorem h60_66 : Mixed 87223 87257 := mixed_join (b:=87252) h60_63 h63_66
private theorem h66_67 : Mixed 87257 87258 := r87257
private theorem h67_68 : Mixed 87258 87277 := g87257
private theorem h68_69 : Mixed 87277 87278 := r87277
private theorem h67_69 : Mixed 87258 87278 := mixed_join (b:=87277) h67_68 h68_69
private theorem h66_69 : Mixed 87257 87278 := mixed_join (b:=87258) h66_67 h67_69
private theorem h69_70 : Mixed 87278 87281 := g87277
private theorem h70_71 : Mixed 87281 87282 := r87281
private theorem h71_72 : Mixed 87282 87293 := g87281
private theorem h70_72 : Mixed 87281 87293 := mixed_join (b:=87282) h70_71 h71_72
private theorem h69_72 : Mixed 87278 87293 := mixed_join (b:=87281) h69_70 h70_72
private theorem h66_72 : Mixed 87257 87293 := mixed_join (b:=87278) h66_69 h69_72
private theorem h60_72 : Mixed 87223 87293 := mixed_join (b:=87257) h60_66 h66_72
private theorem h48_72 : Mixed 87151 87293 := mixed_join (b:=87223) h48_60 h60_72
private theorem h72_73 : Mixed 87293 87294 := r87293
private theorem h73_74 : Mixed 87294 87299 := g87293
private theorem h74_75 : Mixed 87299 87300 := r87299
private theorem h73_75 : Mixed 87294 87300 := mixed_join (b:=87299) h73_74 h74_75
private theorem h72_75 : Mixed 87293 87300 := mixed_join (b:=87294) h72_73 h73_75
private theorem h75_76 : Mixed 87300 87313 := g87299
private theorem h76_77 : Mixed 87313 87314 := r87313
private theorem h77_78 : Mixed 87314 87317 := g87313
private theorem h76_78 : Mixed 87313 87317 := mixed_join (b:=87314) h76_77 h77_78
private theorem h75_78 : Mixed 87300 87317 := mixed_join (b:=87313) h75_76 h76_78
private theorem h72_78 : Mixed 87293 87317 := mixed_join (b:=87300) h72_75 h75_78
private theorem h78_79 : Mixed 87317 87318 := r87317
private theorem h79_80 : Mixed 87318 87323 := g87317
private theorem h80_81 : Mixed 87323 87324 := r87323
private theorem h79_81 : Mixed 87318 87324 := mixed_join (b:=87323) h79_80 h80_81
private theorem h78_81 : Mixed 87317 87324 := mixed_join (b:=87318) h78_79 h79_81
private theorem h81_82 : Mixed 87324 87337 := g87323
private theorem h82_83 : Mixed 87337 87338 := r87337
private theorem h83_84 : Mixed 87338 87359 := g87337
private theorem h82_84 : Mixed 87337 87359 := mixed_join (b:=87338) h82_83 h83_84
private theorem h81_84 : Mixed 87324 87359 := mixed_join (b:=87337) h81_82 h82_84
private theorem h78_84 : Mixed 87317 87359 := mixed_join (b:=87324) h78_81 h81_84
private theorem h72_84 : Mixed 87293 87359 := mixed_join (b:=87317) h72_78 h78_84
private theorem h84_85 : Mixed 87359 87360 := r87359
private theorem h85_86 : Mixed 87360 87383 := g87359
private theorem h86_87 : Mixed 87383 87384 := r87383
private theorem h85_87 : Mixed 87360 87384 := mixed_join (b:=87383) h85_86 h86_87
private theorem h84_87 : Mixed 87359 87384 := mixed_join (b:=87360) h84_85 h85_87
private theorem h87_88 : Mixed 87384 87403 := g87383
private theorem h88_89 : Mixed 87403 87404 := r87403
private theorem h89_90 : Mixed 87404 87407 := g87403
private theorem h88_90 : Mixed 87403 87407 := mixed_join (b:=87404) h88_89 h89_90
private theorem h87_90 : Mixed 87384 87407 := mixed_join (b:=87403) h87_88 h88_90
private theorem h84_90 : Mixed 87359 87407 := mixed_join (b:=87384) h84_87 h87_90
private theorem h90_91 : Mixed 87407 87408 := r87407
private theorem h91_92 : Mixed 87408 87421 := g87407
private theorem h92_93 : Mixed 87421 87422 := r87421
private theorem h91_93 : Mixed 87408 87422 := mixed_join (b:=87421) h91_92 h92_93
private theorem h90_93 : Mixed 87407 87422 := mixed_join (b:=87408) h90_91 h91_93
private theorem h93_94 : Mixed 87422 87427 := g87421
private theorem h94_95 : Mixed 87427 87428 := r87427
private theorem h95_96 : Mixed 87428 87433 := g87427
private theorem h94_96 : Mixed 87427 87433 := mixed_join (b:=87428) h94_95 h95_96
private theorem h93_96 : Mixed 87422 87433 := mixed_join (b:=87427) h93_94 h94_96
private theorem h90_96 : Mixed 87407 87433 := mixed_join (b:=87422) h90_93 h93_96
private theorem h84_96 : Mixed 87359 87433 := mixed_join (b:=87407) h84_90 h90_96
private theorem h72_96 : Mixed 87293 87433 := mixed_join (b:=87359) h72_84 h84_96
private theorem h48_96 : Mixed 87151 87433 := mixed_join (b:=87293) h48_72 h72_96
private theorem h0_96 : Mixed 86861 87433 := mixed_join (b:=87151) h0_48 h48_96
public theorem rows : Mixed 86861 87433 := h0_96
end ButheNumeric.Rect.RectGroup178
