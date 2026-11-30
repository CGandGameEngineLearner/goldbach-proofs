module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup064
private theorem s27479x0_1 : Sum (candidate 27479) 1 192 (-806) := checked (by decide +kernel)
private theorem s27479x1_2 : Sum (candidate 27479) 193 58 184 := checked (by decide +kernel)
private theorem s27479x0_2 : Sum (candidate 27479) 1 250 (-622) := join (a:=1) (n:=192) (m:=58) (z:=(-806)) (w:=184) s27479x0_1 s27479x1_2
private theorem p27479x0_1 : Sum (page 27479) 0 32 33528 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27479x1_2 : Sum (page 27479) 32 32 (-27020) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27479x0_2 : Sum (page 27479) 0 64 6508 := join (a:=0) (n:=32) (m:=32) (z:=33528) (w:=(-27020)) p27479x0_1 p27479x1_2
private theorem p27479x2_3 : Sum (page 27479) 64 32 (-34488) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27479x3_4 : Sum (page 27479) 96 32 24498 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27479x4_5 : Sum (page 27479) 128 14 (-7895) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27479x3_5 : Sum (page 27479) 96 46 16603 := join (a:=96) (n:=32) (m:=14) (z:=24498) (w:=(-7895)) p27479x3_4 p27479x4_5
private theorem p27479x2_5 : Sum (page 27479) 64 78 (-17885) := join (a:=64) (n:=32) (m:=46) (z:=(-34488)) (w:=16603) p27479x2_3 p27479x3_5
private theorem p27479x0_5 : Sum (page 27479) 0 142 (-11377) := join (a:=0) (n:=64) (m:=78) (z:=6508) (w:=(-17885)) p27479x0_2 p27479x2_5
private theorem r27479 : Mixed 27479 27480 := rect_one (certify (K:=250) (blocks:=142) (s:=(-622)) (t:=(-11377)) (by decide +kernel) s27479x0_2 p27479x0_5 (by decide +kernel))
private theorem g27479 : Mixed 27480 27481 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s27481x0_1 : Sum (candidate 27481) 1 192 (-817) := checked (by decide +kernel)
private theorem s27481x1_2 : Sum (candidate 27481) 193 58 180 := checked (by decide +kernel)
private theorem s27481x0_2 : Sum (candidate 27481) 1 250 (-637) := join (a:=1) (n:=192) (m:=58) (z:=(-817)) (w:=180) s27481x0_1 s27481x1_2
private theorem p27481x0_1 : Sum (page 27481) 0 32 33507 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27481x1_2 : Sum (page 27481) 32 32 (-27021) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27481x0_2 : Sum (page 27481) 0 64 6486 := join (a:=0) (n:=32) (m:=32) (z:=33507) (w:=(-27021)) p27481x0_1 p27481x1_2
private theorem p27481x2_3 : Sum (page 27481) 64 32 (-34455) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27481x3_4 : Sum (page 27481) 96 32 24509 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27481x4_5 : Sum (page 27481) 128 14 (-7902) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27481x3_5 : Sum (page 27481) 96 46 16607 := join (a:=96) (n:=32) (m:=14) (z:=24509) (w:=(-7902)) p27481x3_4 p27481x4_5
private theorem p27481x2_5 : Sum (page 27481) 64 78 (-17848) := join (a:=64) (n:=32) (m:=46) (z:=(-34455)) (w:=16607) p27481x2_3 p27481x3_5
private theorem p27481x0_5 : Sum (page 27481) 0 142 (-11362) := join (a:=0) (n:=64) (m:=78) (z:=6486) (w:=(-17848)) p27481x0_2 p27481x2_5
private theorem r27481 : Mixed 27481 27482 := rect_one (certify (K:=250) (blocks:=142) (s:=(-637)) (t:=(-11362)) (by decide +kernel) s27481x0_2 p27481x0_5 (by decide +kernel))
private theorem g27481 : Mixed 27482 27487 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s27487x0_1 : Sum (candidate 27487) 1 192 (-901) := checked (by decide +kernel)
private theorem s27487x1_2 : Sum (candidate 27487) 193 58 253 := checked (by decide +kernel)
private theorem s27487x0_2 : Sum (candidate 27487) 1 250 (-648) := join (a:=1) (n:=192) (m:=58) (z:=(-901)) (w:=253) s27487x0_1 s27487x1_2
private theorem p27487x0_1 : Sum (page 27487) 0 32 33473 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27487x1_2 : Sum (page 27487) 32 32 (-26928) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27487x0_2 : Sum (page 27487) 0 64 6545 := join (a:=0) (n:=32) (m:=32) (z:=33473) (w:=(-26928)) p27487x0_1 p27487x1_2
private theorem p27487x2_3 : Sum (page 27487) 64 32 (-34507) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27487x3_4 : Sum (page 27487) 96 32 24500 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27487x4_5 : Sum (page 27487) 128 14 (-7889) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27487x3_5 : Sum (page 27487) 96 46 16611 := join (a:=96) (n:=32) (m:=14) (z:=24500) (w:=(-7889)) p27487x3_4 p27487x4_5
private theorem p27487x2_5 : Sum (page 27487) 64 78 (-17896) := join (a:=64) (n:=32) (m:=46) (z:=(-34507)) (w:=16611) p27487x2_3 p27487x3_5
private theorem p27487x0_5 : Sum (page 27487) 0 142 (-11351) := join (a:=0) (n:=64) (m:=78) (z:=6545) (w:=(-17896)) p27487x0_2 p27487x2_5
private theorem r27487 : Mixed 27487 27488 := rect_one (certify (K:=250) (blocks:=142) (s:=(-648)) (t:=(-11351)) (by decide +kernel) s27487x0_2 p27487x0_5 (by decide +kernel))
private theorem g27487 : Mixed 27488 27509 := from_sparse (skip_interval (n:=21) (w:=0x4018080a10038080604358083e08048082604128080620) (by decide +kernel))
private theorem s27509x0_1 : Sum (candidate 27509) 1 192 (-782) := checked (by decide +kernel)
private theorem s27509x1_2 : Sum (candidate 27509) 193 57 277 := checked (by decide +kernel)
private theorem s27509x0_2 : Sum (candidate 27509) 1 249 (-505) := join (a:=1) (n:=192) (m:=57) (z:=(-782)) (w:=277) s27509x0_1 s27509x1_2
private theorem p27509x0_1 : Sum (page 27509) 0 32 33441 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27509x1_2 : Sum (page 27509) 32 32 (-27019) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27509x0_2 : Sum (page 27509) 0 64 6422 := join (a:=0) (n:=32) (m:=32) (z:=33441) (w:=(-27019)) p27509x0_1 p27509x1_2
private theorem p27509x2_3 : Sum (page 27509) 64 32 (-34486) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27509x3_4 : Sum (page 27509) 96 32 24474 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27509x4_5 : Sum (page 27509) 128 14 (-7856) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27509x3_5 : Sum (page 27509) 96 46 16618 := join (a:=96) (n:=32) (m:=14) (z:=24474) (w:=(-7856)) p27509x3_4 p27509x4_5
private theorem p27509x2_5 : Sum (page 27509) 64 78 (-17868) := join (a:=64) (n:=32) (m:=46) (z:=(-34486)) (w:=16618) p27509x2_3 p27509x3_5
private theorem p27509x0_5 : Sum (page 27509) 0 142 (-11446) := join (a:=0) (n:=64) (m:=78) (z:=6422) (w:=(-17868)) p27509x0_2 p27509x2_5
private theorem r27509 : Mixed 27509 27510 := rect_one (certify (K:=249) (blocks:=142) (s:=(-505)) (t:=(-11446)) (by decide +kernel) s27509x0_2 p27509x0_5 (by decide +kernel))
private theorem g27509 : Mixed 27510 27527 := from_sparse (skip_interval (n:=17) (w:=0x201810220206a000602038100a020d8201602) (by decide +kernel))
private theorem s27527x0_1 : Sum (candidate 27527) 1 192 (-847) := checked (by decide +kernel)
private theorem s27527x1_2 : Sum (candidate 27527) 193 57 279 := checked (by decide +kernel)
private theorem s27527x0_2 : Sum (candidate 27527) 1 249 (-568) := join (a:=1) (n:=192) (m:=57) (z:=(-847)) (w:=279) s27527x0_1 s27527x1_2
private theorem p27527x0_1 : Sum (page 27527) 0 32 33447 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27527x1_2 : Sum (page 27527) 32 32 (-26908) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27527x0_2 : Sum (page 27527) 0 64 6539 := join (a:=0) (n:=32) (m:=32) (z:=33447) (w:=(-26908)) p27527x0_1 p27527x1_2
private theorem p27527x2_3 : Sum (page 27527) 64 32 (-34384) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27527x3_4 : Sum (page 27527) 96 32 24332 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27527x4_5 : Sum (page 27527) 128 14 (-7870) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27527x3_5 : Sum (page 27527) 96 46 16462 := join (a:=96) (n:=32) (m:=14) (z:=24332) (w:=(-7870)) p27527x3_4 p27527x4_5
private theorem p27527x2_5 : Sum (page 27527) 64 78 (-17922) := join (a:=64) (n:=32) (m:=46) (z:=(-34384)) (w:=16462) p27527x2_3 p27527x3_5
private theorem p27527x0_5 : Sum (page 27527) 0 142 (-11383) := join (a:=0) (n:=64) (m:=78) (z:=6539) (w:=(-17922)) p27527x0_2 p27527x2_5
private theorem r27527 : Mixed 27527 27528 := rect_one (certify (K:=249) (blocks:=142) (s:=(-568)) (t:=(-11383)) (by decide +kernel) s27527x0_2 p27527x0_5 (by decide +kernel))
private theorem g27527 : Mixed 27528 27529 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s27529x0_1 : Sum (candidate 27529) 1 192 (-835) := checked (by decide +kernel)
private theorem s27529x1_2 : Sum (candidate 27529) 193 57 298 := checked (by decide +kernel)
private theorem s27529x0_2 : Sum (candidate 27529) 1 249 (-537) := join (a:=1) (n:=192) (m:=57) (z:=(-835)) (w:=298) s27529x0_1 s27529x1_2
private theorem p27529x0_1 : Sum (page 27529) 0 32 33447 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27529x1_2 : Sum (page 27529) 32 32 (-26915) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27529x0_2 : Sum (page 27529) 0 64 6532 := join (a:=0) (n:=32) (m:=32) (z:=33447) (w:=(-26915)) p27529x0_1 p27529x1_2
private theorem p27529x2_3 : Sum (page 27529) 64 32 (-34402) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27529x3_4 : Sum (page 27529) 96 32 24352 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27529x4_5 : Sum (page 27529) 128 14 (-7896) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27529x3_5 : Sum (page 27529) 96 46 16456 := join (a:=96) (n:=32) (m:=14) (z:=24352) (w:=(-7896)) p27529x3_4 p27529x4_5
private theorem p27529x2_5 : Sum (page 27529) 64 78 (-17946) := join (a:=64) (n:=32) (m:=46) (z:=(-34402)) (w:=16456) p27529x2_3 p27529x3_5
private theorem p27529x0_5 : Sum (page 27529) 0 142 (-11414) := join (a:=0) (n:=64) (m:=78) (z:=6532) (w:=(-17946)) p27529x0_2 p27529x2_5
private theorem r27529 : Mixed 27529 27530 := rect_one (certify (K:=249) (blocks:=142) (s:=(-537)) (t:=(-11414)) (by decide +kernel) s27529x0_2 p27529x0_5 (by decide +kernel))
private theorem g27529 : Mixed 27530 27539 := from_sparse (skip_interval (n:=9) (w:=0x2018400a02058101202) (by decide +kernel))
private theorem s27539x0_1 : Sum (candidate 27539) 1 192 (-773) := checked (by decide +kernel)
private theorem s27539x1_2 : Sum (candidate 27539) 193 57 262 := checked (by decide +kernel)
private theorem s27539x0_2 : Sum (candidate 27539) 1 249 (-511) := join (a:=1) (n:=192) (m:=57) (z:=(-773)) (w:=262) s27539x0_1 s27539x1_2
private theorem p27539x0_1 : Sum (page 27539) 0 32 33407 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27539x1_2 : Sum (page 27539) 32 32 (-26961) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27539x0_2 : Sum (page 27539) 0 64 6446 := join (a:=0) (n:=32) (m:=32) (z:=33407) (w:=(-26961)) p27539x0_1 p27539x1_2
private theorem p27539x2_3 : Sum (page 27539) 64 32 (-34363) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27539x3_4 : Sum (page 27539) 96 32 24344 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27539x4_5 : Sum (page 27539) 128 14 (-7867) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27539x3_5 : Sum (page 27539) 96 46 16477 := join (a:=96) (n:=32) (m:=14) (z:=24344) (w:=(-7867)) p27539x3_4 p27539x4_5
private theorem p27539x2_5 : Sum (page 27539) 64 78 (-17886) := join (a:=64) (n:=32) (m:=46) (z:=(-34363)) (w:=16477) p27539x2_3 p27539x3_5
private theorem p27539x0_5 : Sum (page 27539) 0 142 (-11440) := join (a:=0) (n:=64) (m:=78) (z:=6446) (w:=(-17886)) p27539x0_2 p27539x2_5
private theorem r27539 : Mixed 27539 27540 := rect_one (certify (K:=249) (blocks:=142) (s:=(-511)) (t:=(-11440)) (by decide +kernel) s27539x0_2 p27539x0_5 (by decide +kernel))
private theorem g27539 : Mixed 27540 27541 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s27541x0_1 : Sum (candidate 27541) 1 192 (-778) := checked (by decide +kernel)
private theorem s27541x1_2 : Sum (candidate 27541) 193 57 275 := checked (by decide +kernel)
private theorem s27541x0_2 : Sum (candidate 27541) 1 249 (-503) := join (a:=1) (n:=192) (m:=57) (z:=(-778)) (w:=275) s27541x0_1 s27541x1_2
private theorem p27541x0_1 : Sum (page 27541) 0 32 33425 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27541x1_2 : Sum (page 27541) 32 32 (-26956) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27541x0_2 : Sum (page 27541) 0 64 6469 := join (a:=0) (n:=32) (m:=32) (z:=33425) (w:=(-26956)) p27541x0_1 p27541x1_2
private theorem p27541x2_3 : Sum (page 27541) 64 32 (-34378) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27541x3_4 : Sum (page 27541) 96 32 24318 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27541x4_5 : Sum (page 27541) 128 14 (-7857) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27541x3_5 : Sum (page 27541) 96 46 16461 := join (a:=96) (n:=32) (m:=14) (z:=24318) (w:=(-7857)) p27541x3_4 p27541x4_5
private theorem p27541x2_5 : Sum (page 27541) 64 78 (-17917) := join (a:=64) (n:=32) (m:=46) (z:=(-34378)) (w:=16461) p27541x2_3 p27541x3_5
private theorem p27541x0_5 : Sum (page 27541) 0 142 (-11448) := join (a:=0) (n:=64) (m:=78) (z:=6469) (w:=(-17917)) p27541x0_2 p27541x2_5
private theorem r27541 : Mixed 27541 27542 := rect_one (certify (K:=249) (blocks:=142) (s:=(-503)) (t:=(-11448)) (by decide +kernel) s27541x0_2 p27541x0_5 (by decide +kernel))
private theorem g27541 : Mixed 27542 27551 := from_sparse (skip_interval (n:=9) (w:=0x2048114602028200602) (by decide +kernel))
private theorem s27551x0_1 : Sum (candidate 27551) 1 192 (-877) := checked (by decide +kernel)
private theorem s27551x1_2 : Sum (candidate 27551) 193 57 304 := checked (by decide +kernel)
private theorem s27551x0_2 : Sum (candidate 27551) 1 249 (-573) := join (a:=1) (n:=192) (m:=57) (z:=(-877)) (w:=304) s27551x0_1 s27551x1_2
private theorem p27551x0_1 : Sum (page 27551) 0 32 33411 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27551x1_2 : Sum (page 27551) 32 32 (-26885) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27551x0_2 : Sum (page 27551) 0 64 6526 := join (a:=0) (n:=32) (m:=32) (z:=33411) (w:=(-26885)) p27551x0_1 p27551x1_2
private theorem p27551x2_3 : Sum (page 27551) 64 32 (-34391) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27551x3_4 : Sum (page 27551) 96 32 24334 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27551x4_5 : Sum (page 27551) 128 14 (-7847) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27551x3_5 : Sum (page 27551) 96 46 16487 := join (a:=96) (n:=32) (m:=14) (z:=24334) (w:=(-7847)) p27551x3_4 p27551x4_5
private theorem p27551x2_5 : Sum (page 27551) 64 78 (-17904) := join (a:=64) (n:=32) (m:=46) (z:=(-34391)) (w:=16487) p27551x2_3 p27551x3_5
private theorem p27551x0_5 : Sum (page 27551) 0 142 (-11378) := join (a:=0) (n:=64) (m:=78) (z:=6526) (w:=(-17904)) p27551x0_2 p27551x2_5
private theorem r27551 : Mixed 27551 27552 := rect_one (certify (K:=249) (blocks:=142) (s:=(-573)) (t:=(-11378)) (by decide +kernel) s27551x0_2 p27551x0_5 (by decide +kernel))
private theorem g27551 : Mixed 27552 27581 := from_sparse (skip_interval (n:=29) (w:=0x40180816080c80806042780826100d8080a04158080608038082204018087620) (by decide +kernel))
private theorem s27581x0_1 : Sum (candidate 27581) 1 192 (-823) := checked (by decide +kernel)
private theorem s27581x1_2 : Sum (candidate 27581) 193 57 156 := checked (by decide +kernel)
private theorem s27581x0_2 : Sum (candidate 27581) 1 249 (-667) := join (a:=1) (n:=192) (m:=57) (z:=(-823)) (w:=156) s27581x0_1 s27581x1_2
private theorem p27581x0_1 : Sum (page 27581) 0 32 33361 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27581x1_2 : Sum (page 27581) 32 32 (-26837) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27581x0_2 : Sum (page 27581) 0 64 6524 := join (a:=0) (n:=32) (m:=32) (z:=33361) (w:=(-26837)) p27581x0_1 p27581x1_2
private theorem p27581x2_3 : Sum (page 27581) 64 32 (-34329) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27581x3_4 : Sum (page 27581) 96 32 24407 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27581x4_5 : Sum (page 27581) 128 14 (-7886) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27581x3_5 : Sum (page 27581) 96 46 16521 := join (a:=96) (n:=32) (m:=14) (z:=24407) (w:=(-7886)) p27581x3_4 p27581x4_5
private theorem p27581x2_5 : Sum (page 27581) 64 78 (-17808) := join (a:=64) (n:=32) (m:=46) (z:=(-34329)) (w:=16521) p27581x2_3 p27581x3_5
private theorem p27581x0_5 : Sum (page 27581) 0 142 (-11284) := join (a:=0) (n:=64) (m:=78) (z:=6524) (w:=(-17808)) p27581x0_2 p27581x2_5
private theorem r27581 : Mixed 27581 27582 := rect_one (certify (K:=249) (blocks:=142) (s:=(-667)) (t:=(-11284)) (by decide +kernel) s27581x0_2 p27581x0_5 (by decide +kernel))
private theorem g27581 : Mixed 27582 27583 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s27583x0_1 : Sum (candidate 27583) 1 192 (-850) := checked (by decide +kernel)
private theorem s27583x1_2 : Sum (candidate 27583) 193 57 172 := checked (by decide +kernel)
private theorem s27583x0_2 : Sum (candidate 27583) 1 249 (-678) := join (a:=1) (n:=192) (m:=57) (z:=(-850)) (w:=172) s27583x0_1 s27583x1_2
private theorem p27583x0_1 : Sum (page 27583) 0 32 33368 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27583x1_2 : Sum (page 27583) 32 32 (-26865) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27583x0_2 : Sum (page 27583) 0 64 6503 := join (a:=0) (n:=32) (m:=32) (z:=33368) (w:=(-26865)) p27583x0_1 p27583x1_2
private theorem p27583x2_3 : Sum (page 27583) 64 32 (-34310) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27583x3_4 : Sum (page 27583) 96 32 24414 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27583x4_5 : Sum (page 27583) 128 14 (-7880) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27583x3_5 : Sum (page 27583) 96 46 16534 := join (a:=96) (n:=32) (m:=14) (z:=24414) (w:=(-7880)) p27583x3_4 p27583x4_5
private theorem p27583x2_5 : Sum (page 27583) 64 78 (-17776) := join (a:=64) (n:=32) (m:=46) (z:=(-34310)) (w:=16534) p27583x2_3 p27583x3_5
private theorem p27583x0_5 : Sum (page 27583) 0 142 (-11273) := join (a:=0) (n:=64) (m:=78) (z:=6503) (w:=(-17776)) p27583x0_2 p27583x2_5
private theorem r27583 : Mixed 27583 27584 := rect_one (certify (K:=249) (blocks:=142) (s:=(-678)) (t:=(-11273)) (by decide +kernel) s27583x0_2 p27583x0_5 (by decide +kernel))
private theorem g27583 : Mixed 27584 27611 := from_sparse (skip_interval (n:=27) (w:=0x80608098080a04048080e10058080604028085208018085e04188081240) (by decide +kernel))
private theorem s27611x0_1 : Sum (candidate 27611) 1 192 (-853) := checked (by decide +kernel)
private theorem s27611x1_2 : Sum (candidate 27611) 193 57 218 := checked (by decide +kernel)
private theorem s27611x0_2 : Sum (candidate 27611) 1 249 (-635) := join (a:=1) (n:=192) (m:=57) (z:=(-853)) (w:=218) s27611x0_1 s27611x1_2
private theorem p27611x0_1 : Sum (page 27611) 0 32 33407 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27611x1_2 : Sum (page 27611) 32 32 (-26958) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27611x0_2 : Sum (page 27611) 0 64 6449 := join (a:=0) (n:=32) (m:=32) (z:=33407) (w:=(-26958)) p27611x0_1 p27611x1_2
private theorem p27611x2_3 : Sum (page 27611) 64 32 (-34317) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27611x3_4 : Sum (page 27611) 96 32 24367 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27611x4_5 : Sum (page 27611) 128 14 (-7815) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27611x3_5 : Sum (page 27611) 96 46 16552 := join (a:=96) (n:=32) (m:=14) (z:=24367) (w:=(-7815)) p27611x3_4 p27611x4_5
private theorem p27611x2_5 : Sum (page 27611) 64 78 (-17765) := join (a:=64) (n:=32) (m:=46) (z:=(-34317)) (w:=16552) p27611x2_3 p27611x3_5
private theorem p27611x0_5 : Sum (page 27611) 0 142 (-11316) := join (a:=0) (n:=64) (m:=78) (z:=6449) (w:=(-17765)) p27611x0_2 p27611x2_5
private theorem r27611 : Mixed 27611 27612 := rect_one (certify (K:=249) (blocks:=142) (s:=(-635)) (t:=(-11316)) (by decide +kernel) s27611x0_2 p27611x0_5 (by decide +kernel))
private theorem g27611 : Mixed 27612 27617 := from_sparse (skip_interval (n:=5) (w:=0x20018086a04) (by decide +kernel))
private theorem s27617x0_1 : Sum (candidate 27617) 1 192 (-763) := checked (by decide +kernel)
private theorem s27617x1_2 : Sum (candidate 27617) 193 57 220 := checked (by decide +kernel)
private theorem s27617x0_2 : Sum (candidate 27617) 1 249 (-543) := join (a:=1) (n:=192) (m:=57) (z:=(-763)) (w:=220) s27617x0_1 s27617x1_2
private theorem p27617x0_1 : Sum (page 27617) 0 32 33298 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27617x1_2 : Sum (page 27617) 32 32 (-26868) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27617x0_2 : Sum (page 27617) 0 64 6430 := join (a:=0) (n:=32) (m:=32) (z:=33298) (w:=(-26868)) p27617x0_1 p27617x1_2
private theorem p27617x2_3 : Sum (page 27617) 64 32 (-34293) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27617x3_4 : Sum (page 27617) 96 32 24274 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27617x4_5 : Sum (page 27617) 128 14 (-7819) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27617x3_5 : Sum (page 27617) 96 46 16455 := join (a:=96) (n:=32) (m:=14) (z:=24274) (w:=(-7819)) p27617x3_4 p27617x4_5
private theorem p27617x2_5 : Sum (page 27617) 64 78 (-17838) := join (a:=64) (n:=32) (m:=46) (z:=(-34293)) (w:=16455) p27617x2_3 p27617x3_5
private theorem p27617x0_5 : Sum (page 27617) 0 142 (-11408) := join (a:=0) (n:=64) (m:=78) (z:=6430) (w:=(-17838)) p27617x0_2 p27617x2_5
private theorem r27617 : Mixed 27617 27618 := rect_one (certify (K:=249) (blocks:=142) (s:=(-543)) (t:=(-11408)) (by decide +kernel) s27617x0_2 p27617x0_5 (by decide +kernel))
private theorem g27617 : Mixed 27618 27631 := from_sparse (skip_interval (n:=13) (w:=0x20381006023e8202e02288108e02) (by decide +kernel))
private theorem s27631x0_1 : Sum (candidate 27631) 1 192 (-681) := checked (by decide +kernel)
private theorem s27631x1_2 : Sum (candidate 27631) 193 58 172 := checked (by decide +kernel)
private theorem s27631x0_2 : Sum (candidate 27631) 1 250 (-509) := join (a:=1) (n:=192) (m:=58) (z:=(-681)) (w:=172) s27631x0_1 s27631x1_2
private theorem p27631x0_1 : Sum (page 27631) 0 32 33291 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27631x1_2 : Sum (page 27631) 32 32 (-26801) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27631x0_2 : Sum (page 27631) 0 64 6490 := join (a:=0) (n:=32) (m:=32) (z:=33291) (w:=(-26801)) p27631x0_1 p27631x1_2
private theorem p27631x2_3 : Sum (page 27631) 64 32 (-34366) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27631x3_4 : Sum (page 27631) 96 32 24216 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27631x4_5 : Sum (page 27631) 128 13 (-6330) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27631x3_5 : Sum (page 27631) 96 45 17886 := join (a:=96) (n:=32) (m:=13) (z:=24216) (w:=(-6330)) p27631x3_4 p27631x4_5
private theorem p27631x2_5 : Sum (page 27631) 64 77 (-16480) := join (a:=64) (n:=32) (m:=45) (z:=(-34366)) (w:=17886) p27631x2_3 p27631x3_5
private theorem p27631x0_5 : Sum (page 27631) 0 141 (-9990) := join (a:=0) (n:=64) (m:=77) (z:=6490) (w:=(-16480)) p27631x0_2 p27631x2_5
private theorem r27631 : Mixed 27631 27632 := rect_one (certify (K:=250) (blocks:=141) (s:=(-509)) (t:=(-9990)) (by decide +kernel) s27631x0_2 p27631x0_5 (by decide +kernel))
private theorem g27631 : Mixed 27632 27647 := from_sparse (skip_interval (n:=15) (w:=0x80604038090608048083a04028080610) (by decide +kernel))
private theorem s27647x0_1 : Sum (candidate 27647) 1 192 (-777) := checked (by decide +kernel)
private theorem s27647x1_2 : Sum (candidate 27647) 193 58 130 := checked (by decide +kernel)
private theorem s27647x0_2 : Sum (candidate 27647) 1 250 (-647) := join (a:=1) (n:=192) (m:=58) (z:=(-777)) (w:=130) s27647x0_1 s27647x1_2
private theorem p27647x0_1 : Sum (page 27647) 0 32 33330 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27647x1_2 : Sum (page 27647) 32 32 (-26872) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27647x0_2 : Sum (page 27647) 0 64 6458 := join (a:=0) (n:=32) (m:=32) (z:=33330) (w:=(-26872)) p27647x0_1 p27647x1_2
private theorem p27647x2_3 : Sum (page 27647) 64 32 (-34245) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27647x3_4 : Sum (page 27647) 96 32 24273 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27647x4_5 : Sum (page 27647) 128 13 (-6338) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27647x3_5 : Sum (page 27647) 96 45 17935 := join (a:=96) (n:=32) (m:=13) (z:=24273) (w:=(-6338)) p27647x3_4 p27647x4_5
private theorem p27647x2_5 : Sum (page 27647) 64 77 (-16310) := join (a:=64) (n:=32) (m:=45) (z:=(-34245)) (w:=17935) p27647x2_3 p27647x3_5
private theorem p27647x0_5 : Sum (page 27647) 0 141 (-9852) := join (a:=0) (n:=64) (m:=77) (z:=6458) (w:=(-16310)) p27647x0_2 p27647x2_5
private theorem r27647 : Mixed 27647 27648 := rect_one (certify (K:=250) (blocks:=141) (s:=(-647)) (t:=(-9852)) (by decide +kernel) s27647x0_2 p27647x0_5 (by decide +kernel))
private theorem g27647 : Mixed 27648 27653 := from_sparse (skip_interval (n:=5) (w:=0x401808561b) (by decide +kernel))
private theorem s27653x0_1 : Sum (candidate 27653) 1 192 (-840) := checked (by decide +kernel)
private theorem s27653x1_2 : Sum (candidate 27653) 193 58 160 := checked (by decide +kernel)
private theorem s27653x0_2 : Sum (candidate 27653) 1 250 (-680) := join (a:=1) (n:=192) (m:=58) (z:=(-840)) (w:=160) s27653x0_1 s27653x1_2
private theorem p27653x0_1 : Sum (page 27653) 0 32 33276 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27653x1_2 : Sum (page 27653) 32 32 (-26844) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27653x0_2 : Sum (page 27653) 0 64 6432 := join (a:=0) (n:=32) (m:=32) (z:=33276) (w:=(-26844)) p27653x0_1 p27653x1_2
private theorem p27653x2_3 : Sum (page 27653) 64 32 (-34233) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27653x3_4 : Sum (page 27653) 96 32 24314 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27653x4_5 : Sum (page 27653) 128 13 (-6332) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27653x3_5 : Sum (page 27653) 96 45 17982 := join (a:=96) (n:=32) (m:=13) (z:=24314) (w:=(-6332)) p27653x3_4 p27653x4_5
private theorem p27653x2_5 : Sum (page 27653) 64 77 (-16251) := join (a:=64) (n:=32) (m:=45) (z:=(-34233)) (w:=17982) p27653x2_3 p27653x3_5
private theorem p27653x0_5 : Sum (page 27653) 0 141 (-9819) := join (a:=0) (n:=64) (m:=77) (z:=6432) (w:=(-16251)) p27653x0_2 p27653x2_5
private theorem r27653 : Mixed 27653 27654 := rect_one (certify (K:=250) (blocks:=141) (s:=(-680)) (t:=(-9819)) (by decide +kernel) s27653x0_2 p27653x0_5 (by decide +kernel))
private theorem g27653 : Mixed 27654 27673 := from_sparse (skip_interval (n:=19) (w:=0x200e02018109202028400602458102202048200a02) (by decide +kernel))
private theorem s27673x0_1 : Sum (candidate 27673) 1 192 (-878) := checked (by decide +kernel)
private theorem s27673x1_2 : Sum (candidate 27673) 193 58 91 := checked (by decide +kernel)
private theorem s27673x0_2 : Sum (candidate 27673) 1 250 (-787) := join (a:=1) (n:=192) (m:=58) (z:=(-878)) (w:=91) s27673x0_1 s27673x1_2
private theorem p27673x0_1 : Sum (page 27673) 0 32 33242 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27673x1_2 : Sum (page 27673) 32 32 (-26774) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27673x0_2 : Sum (page 27673) 0 64 6468 := join (a:=0) (n:=32) (m:=32) (z:=33242) (w:=(-26774)) p27673x0_1 p27673x1_2
private theorem p27673x2_3 : Sum (page 27673) 64 32 (-34216) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27673x3_4 : Sum (page 27673) 96 32 24350 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27673x4_5 : Sum (page 27673) 128 13 (-6314) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27673x3_5 : Sum (page 27673) 96 45 18036 := join (a:=96) (n:=32) (m:=13) (z:=24350) (w:=(-6314)) p27673x3_4 p27673x4_5
private theorem p27673x2_5 : Sum (page 27673) 64 77 (-16180) := join (a:=64) (n:=32) (m:=45) (z:=(-34216)) (w:=18036) p27673x2_3 p27673x3_5
private theorem p27673x0_5 : Sum (page 27673) 0 141 (-9712) := join (a:=0) (n:=64) (m:=77) (z:=6468) (w:=(-16180)) p27673x0_2 p27673x2_5
private theorem r27673 : Mixed 27673 27674 := rect_one (certify (K:=250) (blocks:=141) (s:=(-787)) (t:=(-9712)) (by decide +kernel) s27673x0_2 p27673x0_5 (by decide +kernel))
private theorem g27673 : Mixed 27674 27689 := from_sparse (skip_interval (n:=15) (w:=0x20060202810260201880b202068103602) (by decide +kernel))
private theorem s27689x0_1 : Sum (candidate 27689) 1 192 (-790) := checked (by decide +kernel)
private theorem s27689x1_2 : Sum (candidate 27689) 193 58 128 := checked (by decide +kernel)
private theorem s27689x0_2 : Sum (candidate 27689) 1 250 (-662) := join (a:=1) (n:=192) (m:=58) (z:=(-790)) (w:=128) s27689x0_1 s27689x1_2
private theorem p27689x0_1 : Sum (page 27689) 0 32 33238 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27689x1_2 : Sum (page 27689) 32 32 (-26805) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27689x0_2 : Sum (page 27689) 0 64 6433 := join (a:=0) (n:=32) (m:=32) (z:=33238) (w:=(-26805)) p27689x0_1 p27689x1_2
private theorem p27689x2_3 : Sum (page 27689) 64 32 (-34246) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27689x3_4 : Sum (page 27689) 96 32 24318 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27689x4_5 : Sum (page 27689) 128 13 (-6342) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27689x3_5 : Sum (page 27689) 96 45 17976 := join (a:=96) (n:=32) (m:=13) (z:=24318) (w:=(-6342)) p27689x3_4 p27689x4_5
private theorem p27689x2_5 : Sum (page 27689) 64 77 (-16270) := join (a:=64) (n:=32) (m:=45) (z:=(-34246)) (w:=17976) p27689x2_3 p27689x3_5
private theorem p27689x0_5 : Sum (page 27689) 0 141 (-9837) := join (a:=0) (n:=64) (m:=77) (z:=6433) (w:=(-16270)) p27689x0_2 p27689x2_5
private theorem r27689 : Mixed 27689 27690 := rect_one (certify (K:=250) (blocks:=141) (s:=(-662)) (t:=(-9837)) (by decide +kernel) s27689x0_2 p27689x0_5 (by decide +kernel))
private theorem g27689 : Mixed 27690 27691 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s27691x0_1 : Sum (candidate 27691) 1 192 (-797) := checked (by decide +kernel)
private theorem s27691x1_2 : Sum (candidate 27691) 193 58 117 := checked (by decide +kernel)
private theorem s27691x0_2 : Sum (candidate 27691) 1 250 (-680) := join (a:=1) (n:=192) (m:=58) (z:=(-797)) (w:=117) s27691x0_1 s27691x1_2
private theorem p27691x0_1 : Sum (page 27691) 0 32 33215 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27691x1_2 : Sum (page 27691) 32 32 (-26770) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27691x0_2 : Sum (page 27691) 0 64 6445 := join (a:=0) (n:=32) (m:=32) (z:=33215) (w:=(-26770)) p27691x0_1 p27691x1_2
private theorem p27691x2_3 : Sum (page 27691) 64 32 (-34244) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27691x3_4 : Sum (page 27691) 96 32 24316 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27691x4_5 : Sum (page 27691) 128 13 (-6336) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27691x3_5 : Sum (page 27691) 96 45 17980 := join (a:=96) (n:=32) (m:=13) (z:=24316) (w:=(-6336)) p27691x3_4 p27691x4_5
private theorem p27691x2_5 : Sum (page 27691) 64 77 (-16264) := join (a:=64) (n:=32) (m:=45) (z:=(-34244)) (w:=17980) p27691x2_3 p27691x3_5
private theorem p27691x0_5 : Sum (page 27691) 0 141 (-9819) := join (a:=0) (n:=64) (m:=77) (z:=6445) (w:=(-16264)) p27691x0_2 p27691x2_5
private theorem r27691 : Mixed 27691 27692 := rect_one (certify (K:=250) (blocks:=141) (s:=(-680)) (t:=(-9819)) (by decide +kernel) s27691x0_2 p27691x0_5 (by decide +kernel))
private theorem g27691 : Mixed 27692 27697 := from_sparse (skip_interval (n:=5) (w:=0x10028081204) (by decide +kernel))
private theorem s27697x0_1 : Sum (candidate 27697) 1 192 (-712) := checked (by decide +kernel)
private theorem s27697x1_2 : Sum (candidate 27697) 193 58 117 := checked (by decide +kernel)
private theorem s27697x0_2 : Sum (candidate 27697) 1 250 (-595) := join (a:=1) (n:=192) (m:=58) (z:=(-712)) (w:=117) s27697x0_1 s27697x1_2
private theorem p27697x0_1 : Sum (page 27697) 0 32 33242 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27697x1_2 : Sum (page 27697) 32 32 (-26860) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27697x0_2 : Sum (page 27697) 0 64 6382 := join (a:=0) (n:=32) (m:=32) (z:=33242) (w:=(-26860)) p27697x0_1 p27697x1_2
private theorem p27697x2_3 : Sum (page 27697) 64 32 (-34271) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27697x3_4 : Sum (page 27697) 96 32 24305 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27697x4_5 : Sum (page 27697) 128 13 (-6320) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27697x3_5 : Sum (page 27697) 96 45 17985 := join (a:=96) (n:=32) (m:=13) (z:=24305) (w:=(-6320)) p27697x3_4 p27697x4_5
private theorem p27697x2_5 : Sum (page 27697) 64 77 (-16286) := join (a:=64) (n:=32) (m:=45) (z:=(-34271)) (w:=17985) p27697x2_3 p27697x3_5
private theorem p27697x0_5 : Sum (page 27697) 0 141 (-9904) := join (a:=0) (n:=64) (m:=77) (z:=6382) (w:=(-16286)) p27697x0_2 p27697x2_5
private theorem r27697 : Mixed 27697 27698 := rect_one (certify (K:=250) (blocks:=141) (s:=(-595)) (t:=(-9904)) (by decide +kernel) s27697x0_2 p27697x0_5 (by decide +kernel))
private theorem g27697 : Mixed 27698 27701 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s27701x0_1 : Sum (candidate 27701) 1 192 (-736) := checked (by decide +kernel)
private theorem s27701x1_2 : Sum (candidate 27701) 193 58 54 := checked (by decide +kernel)
private theorem s27701x0_2 : Sum (candidate 27701) 1 250 (-682) := join (a:=1) (n:=192) (m:=58) (z:=(-736)) (w:=54) s27701x0_1 s27701x1_2
private theorem p27701x0_1 : Sum (page 27701) 0 32 33296 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27701x1_2 : Sum (page 27701) 32 32 (-26820) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27701x0_2 : Sum (page 27701) 0 64 6476 := join (a:=0) (n:=32) (m:=32) (z:=33296) (w:=(-26820)) p27701x0_1 p27701x1_2
private theorem p27701x2_3 : Sum (page 27701) 64 32 (-34270) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27701x3_4 : Sum (page 27701) 96 32 24292 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27701x4_5 : Sum (page 27701) 128 13 (-6315) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27701x3_5 : Sum (page 27701) 96 45 17977 := join (a:=96) (n:=32) (m:=13) (z:=24292) (w:=(-6315)) p27701x3_4 p27701x4_5
private theorem p27701x2_5 : Sum (page 27701) 64 77 (-16293) := join (a:=64) (n:=32) (m:=45) (z:=(-34270)) (w:=17977) p27701x2_3 p27701x3_5
private theorem p27701x0_5 : Sum (page 27701) 0 141 (-9817) := join (a:=0) (n:=64) (m:=77) (z:=6476) (w:=(-16293)) p27701x0_2 p27701x2_5
private theorem r27701 : Mixed 27701 27702 := rect_one (certify (K:=250) (blocks:=141) (s:=(-682)) (t:=(-9817)) (by decide +kernel) s27701x0_2 p27701x0_5 (by decide +kernel))
private theorem g27701 : Mixed 27702 27733 := from_sparse (skip_interval (n:=31) (w:=0x1016020d8400e020c8100602098206a02018100a020390012023c810ce02018201a02) (by decide +kernel))
private theorem s27733x0_1 : Sum (candidate 27733) 1 192 (-718) := checked (by decide +kernel)
private theorem s27733x1_2 : Sum (candidate 27733) 193 57 149 := checked (by decide +kernel)
private theorem s27733x0_2 : Sum (candidate 27733) 1 249 (-569) := join (a:=1) (n:=192) (m:=57) (z:=(-718)) (w:=149) s27733x0_1 s27733x1_2
private theorem p27733x0_1 : Sum (page 27733) 0 32 33169 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27733x1_2 : Sum (page 27733) 32 32 (-26799) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27733x0_2 : Sum (page 27733) 0 64 6370 := join (a:=0) (n:=32) (m:=32) (z:=33169) (w:=(-26799)) p27733x0_1 p27733x1_2
private theorem p27733x2_3 : Sum (page 27733) 64 32 (-34113) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27733x3_4 : Sum (page 27733) 96 32 24149 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27733x4_5 : Sum (page 27733) 128 13 (-6294) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27733x3_5 : Sum (page 27733) 96 45 17855 := join (a:=96) (n:=32) (m:=13) (z:=24149) (w:=(-6294)) p27733x3_4 p27733x4_5
private theorem p27733x2_5 : Sum (page 27733) 64 77 (-16258) := join (a:=64) (n:=32) (m:=45) (z:=(-34113)) (w:=17855) p27733x2_3 p27733x3_5
private theorem p27733x0_5 : Sum (page 27733) 0 141 (-9888) := join (a:=0) (n:=64) (m:=77) (z:=6370) (w:=(-16258)) p27733x0_2 p27733x2_5
private theorem r27733 : Mixed 27733 27734 := rect_one (certify (K:=249) (blocks:=141) (s:=(-569)) (t:=(-9888)) (by decide +kernel) s27733x0_2 p27733x0_5 (by decide +kernel))
private theorem g27733 : Mixed 27734 27737 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s27737x0_1 : Sum (candidate 27737) 1 192 (-692) := checked (by decide +kernel)
private theorem s27737x1_2 : Sum (candidate 27737) 193 57 138 := checked (by decide +kernel)
private theorem s27737x0_2 : Sum (candidate 27737) 1 249 (-554) := join (a:=1) (n:=192) (m:=57) (z:=(-692)) (w:=138) s27737x0_1 s27737x1_2
private theorem p27737x0_1 : Sum (page 27737) 0 32 33215 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27737x1_2 : Sum (page 27737) 32 32 (-26741) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27737x0_2 : Sum (page 27737) 0 64 6474 := join (a:=0) (n:=32) (m:=32) (z:=33215) (w:=(-26741)) p27737x0_1 p27737x1_2
private theorem p27737x2_3 : Sum (page 27737) 64 32 (-34207) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27737x3_4 : Sum (page 27737) 96 32 24136 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27737x4_5 : Sum (page 27737) 128 13 (-6306) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27737x3_5 : Sum (page 27737) 96 45 17830 := join (a:=96) (n:=32) (m:=13) (z:=24136) (w:=(-6306)) p27737x3_4 p27737x4_5
private theorem p27737x2_5 : Sum (page 27737) 64 77 (-16377) := join (a:=64) (n:=32) (m:=45) (z:=(-34207)) (w:=17830) p27737x2_3 p27737x3_5
private theorem p27737x0_5 : Sum (page 27737) 0 141 (-9903) := join (a:=0) (n:=64) (m:=77) (z:=6474) (w:=(-16377)) p27737x0_2 p27737x2_5
private theorem r27737 : Mixed 27737 27738 := rect_one (certify (K:=249) (blocks:=141) (s:=(-554)) (t:=(-9903)) (by decide +kernel) s27737x0_2 p27737x0_5 (by decide +kernel))
private theorem g27737 : Mixed 27738 27739 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s27739x0_1 : Sum (candidate 27739) 1 192 (-726) := checked (by decide +kernel)
private theorem s27739x1_2 : Sum (candidate 27739) 193 57 144 := checked (by decide +kernel)
private theorem s27739x0_2 : Sum (candidate 27739) 1 249 (-582) := join (a:=1) (n:=192) (m:=57) (z:=(-726)) (w:=144) s27739x0_1 s27739x1_2
private theorem p27739x0_1 : Sum (page 27739) 0 32 33236 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27739x1_2 : Sum (page 27739) 32 32 (-26749) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27739x0_2 : Sum (page 27739) 0 64 6487 := join (a:=0) (n:=32) (m:=32) (z:=33236) (w:=(-26749)) p27739x0_1 p27739x1_2
private theorem p27739x2_3 : Sum (page 27739) 64 32 (-34200) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27739x3_4 : Sum (page 27739) 96 32 24145 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27739x4_5 : Sum (page 27739) 128 13 (-6307) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27739x3_5 : Sum (page 27739) 96 45 17838 := join (a:=96) (n:=32) (m:=13) (z:=24145) (w:=(-6307)) p27739x3_4 p27739x4_5
private theorem p27739x2_5 : Sum (page 27739) 64 77 (-16362) := join (a:=64) (n:=32) (m:=45) (z:=(-34200)) (w:=17838) p27739x2_3 p27739x3_5
private theorem p27739x0_5 : Sum (page 27739) 0 141 (-9875) := join (a:=0) (n:=64) (m:=77) (z:=6487) (w:=(-16362)) p27739x0_2 p27739x2_5
private theorem r27739 : Mixed 27739 27740 := rect_one (certify (K:=249) (blocks:=141) (s:=(-582)) (t:=(-9875)) (by decide +kernel) s27739x0_2 p27739x0_5 (by decide +kernel))
private theorem g27739 : Mixed 27740 27743 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s27743x0_1 : Sum (candidate 27743) 1 192 (-808) := checked (by decide +kernel)
private theorem s27743x1_2 : Sum (candidate 27743) 193 57 134 := checked (by decide +kernel)
private theorem s27743x0_2 : Sum (candidate 27743) 1 249 (-674) := join (a:=1) (n:=192) (m:=57) (z:=(-808)) (w:=134) s27743x0_1 s27743x1_2
private theorem p27743x0_1 : Sum (page 27743) 0 32 33199 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27743x1_2 : Sum (page 27743) 32 32 (-26697) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27743x0_2 : Sum (page 27743) 0 64 6502 := join (a:=0) (n:=32) (m:=32) (z:=33199) (w:=(-26697)) p27743x0_1 p27743x1_2
private theorem p27743x2_3 : Sum (page 27743) 64 32 (-34149) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27743x3_4 : Sum (page 27743) 96 32 24182 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27743x4_5 : Sum (page 27743) 128 13 (-6318) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27743x3_5 : Sum (page 27743) 96 45 17864 := join (a:=96) (n:=32) (m:=13) (z:=24182) (w:=(-6318)) p27743x3_4 p27743x4_5
private theorem p27743x2_5 : Sum (page 27743) 64 77 (-16285) := join (a:=64) (n:=32) (m:=45) (z:=(-34149)) (w:=17864) p27743x2_3 p27743x3_5
private theorem p27743x0_5 : Sum (page 27743) 0 141 (-9783) := join (a:=0) (n:=64) (m:=77) (z:=6502) (w:=(-16285)) p27743x0_2 p27743x2_5
private theorem r27743 : Mixed 27743 27744 := rect_one (certify (K:=249) (blocks:=141) (s:=(-674)) (t:=(-9783)) (by decide +kernel) s27743x0_2 p27743x0_5 (by decide +kernel))
private theorem g27743 : Mixed 27744 27749 := from_sparse (skip_interval (n:=5) (w:=0x4048080a20) (by decide +kernel))
private theorem s27749x0_1 : Sum (candidate 27749) 1 192 (-834) := checked (by decide +kernel)
private theorem s27749x1_2 : Sum (candidate 27749) 193 57 125 := checked (by decide +kernel)
private theorem s27749x0_2 : Sum (candidate 27749) 1 249 (-709) := join (a:=1) (n:=192) (m:=57) (z:=(-834)) (w:=125) s27749x0_1 s27749x1_2
private theorem p27749x0_1 : Sum (page 27749) 0 32 33157 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27749x1_2 : Sum (page 27749) 32 32 (-26729) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27749x0_2 : Sum (page 27749) 0 64 6428 := join (a:=0) (n:=32) (m:=32) (z:=33157) (w:=(-26729)) p27749x0_1 p27749x1_2
private theorem p27749x2_3 : Sum (page 27749) 64 32 (-34114) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27749x3_4 : Sum (page 27749) 96 32 24267 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27749x4_5 : Sum (page 27749) 128 13 (-6329) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27749x3_5 : Sum (page 27749) 96 45 17938 := join (a:=96) (n:=32) (m:=13) (z:=24267) (w:=(-6329)) p27749x3_4 p27749x4_5
private theorem p27749x2_5 : Sum (page 27749) 64 77 (-16176) := join (a:=64) (n:=32) (m:=45) (z:=(-34114)) (w:=17938) p27749x2_3 p27749x3_5
private theorem p27749x0_5 : Sum (page 27749) 0 141 (-9748) := join (a:=0) (n:=64) (m:=77) (z:=6428) (w:=(-16176)) p27749x0_2 p27749x2_5
private theorem r27749 : Mixed 27749 27750 := rect_one (certify (K:=249) (blocks:=141) (s:=(-709)) (t:=(-9748)) (by decide +kernel) s27749x0_2 p27749x0_5 (by decide +kernel))
private theorem g27749 : Mixed 27750 27751 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s27751x0_1 : Sum (candidate 27751) 1 192 (-837) := checked (by decide +kernel)
private theorem s27751x1_2 : Sum (candidate 27751) 193 57 132 := checked (by decide +kernel)
private theorem s27751x0_2 : Sum (candidate 27751) 1 249 (-705) := join (a:=1) (n:=192) (m:=57) (z:=(-837)) (w:=132) s27751x0_1 s27751x1_2
private theorem p27751x0_1 : Sum (page 27751) 0 32 33183 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27751x1_2 : Sum (page 27751) 32 32 (-26724) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27751x0_2 : Sum (page 27751) 0 64 6459 := join (a:=0) (n:=32) (m:=32) (z:=33183) (w:=(-26724)) p27751x0_1 p27751x1_2
private theorem p27751x2_3 : Sum (page 27751) 64 32 (-34148) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27751x3_4 : Sum (page 27751) 96 32 24244 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27751x4_5 : Sum (page 27751) 128 13 (-6307) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27751x3_5 : Sum (page 27751) 96 45 17937 := join (a:=96) (n:=32) (m:=13) (z:=24244) (w:=(-6307)) p27751x3_4 p27751x4_5
private theorem p27751x2_5 : Sum (page 27751) 64 77 (-16211) := join (a:=64) (n:=32) (m:=45) (z:=(-34148)) (w:=17937) p27751x2_3 p27751x3_5
private theorem p27751x0_5 : Sum (page 27751) 0 141 (-9752) := join (a:=0) (n:=64) (m:=77) (z:=6459) (w:=(-16211)) p27751x0_2 p27751x2_5
private theorem r27751 : Mixed 27751 27752 := rect_one (certify (K:=249) (blocks:=141) (s:=(-705)) (t:=(-9752)) (by decide +kernel) s27751x0_2 p27751x0_5 (by decide +kernel))
private theorem g27751 : Mixed 27752 27763 := from_sparse (skip_interval (n:=11) (w:=0x82210018085204028080608) (by decide +kernel))
private theorem s27763x0_1 : Sum (candidate 27763) 1 192 (-853) := checked (by decide +kernel)
private theorem s27763x1_2 : Sum (candidate 27763) 193 57 139 := checked (by decide +kernel)
private theorem s27763x0_2 : Sum (candidate 27763) 1 249 (-714) := join (a:=1) (n:=192) (m:=57) (z:=(-853)) (w:=139) s27763x0_1 s27763x1_2
private theorem p27763x0_1 : Sum (page 27763) 0 32 33200 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27763x1_2 : Sum (page 27763) 32 32 (-26769) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27763x0_2 : Sum (page 27763) 0 64 6431 := join (a:=0) (n:=32) (m:=32) (z:=33200) (w:=(-26769)) p27763x0_1 p27763x1_2
private theorem p27763x2_3 : Sum (page 27763) 64 32 (-34127) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27763x3_4 : Sum (page 27763) 96 32 24278 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27763x4_5 : Sum (page 27763) 128 13 (-6325) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27763x3_5 : Sum (page 27763) 96 45 17953 := join (a:=96) (n:=32) (m:=13) (z:=24278) (w:=(-6325)) p27763x3_4 p27763x4_5
private theorem p27763x2_5 : Sum (page 27763) 64 77 (-16174) := join (a:=64) (n:=32) (m:=45) (z:=(-34127)) (w:=17953) p27763x2_3 p27763x3_5
private theorem p27763x0_5 : Sum (page 27763) 0 141 (-9743) := join (a:=0) (n:=64) (m:=77) (z:=6431) (w:=(-16174)) p27763x0_2 p27763x2_5
private theorem r27763 : Mixed 27763 27764 := rect_one (certify (K:=249) (blocks:=141) (s:=(-714)) (t:=(-9743)) (by decide +kernel) s27763x0_2 p27763x0_5 (by decide +kernel))
private theorem g27763 : Mixed 27764 27767 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s27767x0_1 : Sum (candidate 27767) 1 192 (-870) := checked (by decide +kernel)
private theorem s27767x1_2 : Sum (candidate 27767) 193 57 160 := checked (by decide +kernel)
private theorem s27767x0_2 : Sum (candidate 27767) 1 249 (-710) := join (a:=1) (n:=192) (m:=57) (z:=(-870)) (w:=160) s27767x0_1 s27767x1_2
private theorem p27767x0_1 : Sum (page 27767) 0 32 33141 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27767x1_2 : Sum (page 27767) 32 32 (-26733) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27767x0_2 : Sum (page 27767) 0 64 6408 := join (a:=0) (n:=32) (m:=32) (z:=33141) (w:=(-26733)) p27767x0_1 p27767x1_2
private theorem p27767x2_3 : Sum (page 27767) 64 32 (-34107) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27767x3_4 : Sum (page 27767) 96 32 24259 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27767x4_5 : Sum (page 27767) 128 13 (-6307) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27767x3_5 : Sum (page 27767) 96 45 17952 := join (a:=96) (n:=32) (m:=13) (z:=24259) (w:=(-6307)) p27767x3_4 p27767x4_5
private theorem p27767x2_5 : Sum (page 27767) 64 77 (-16155) := join (a:=64) (n:=32) (m:=45) (z:=(-34107)) (w:=17952) p27767x2_3 p27767x3_5
private theorem p27767x0_5 : Sum (page 27767) 0 141 (-9747) := join (a:=0) (n:=64) (m:=77) (z:=6408) (w:=(-16155)) p27767x0_2 p27767x2_5
private theorem r27767 : Mixed 27767 27768 := rect_one (certify (K:=249) (blocks:=141) (s:=(-710)) (t:=(-9747)) (by decide +kernel) s27767x0_2 p27767x0_5 (by decide +kernel))
private theorem g27767 : Mixed 27768 27773 := from_sparse (skip_interval (n:=5) (w:=0x4018080e08) (by decide +kernel))
private theorem s27773x0_1 : Sum (candidate 27773) 1 192 (-816) := checked (by decide +kernel)
private theorem s27773x1_2 : Sum (candidate 27773) 193 57 120 := checked (by decide +kernel)
private theorem s27773x0_2 : Sum (candidate 27773) 1 249 (-696) := join (a:=1) (n:=192) (m:=57) (z:=(-816)) (w:=120) s27773x0_1 s27773x1_2
private theorem p27773x0_1 : Sum (page 27773) 0 32 33185 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27773x1_2 : Sum (page 27773) 32 32 (-26721) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27773x0_2 : Sum (page 27773) 0 64 6464 := join (a:=0) (n:=32) (m:=32) (z:=33185) (w:=(-26721)) p27773x0_1 p27773x1_2
private theorem p27773x2_3 : Sum (page 27773) 64 32 (-34164) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27773x3_4 : Sum (page 27773) 96 32 24223 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27773x4_5 : Sum (page 27773) 128 13 (-6284) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27773x3_5 : Sum (page 27773) 96 45 17939 := join (a:=96) (n:=32) (m:=13) (z:=24223) (w:=(-6284)) p27773x3_4 p27773x4_5
private theorem p27773x2_5 : Sum (page 27773) 64 77 (-16225) := join (a:=64) (n:=32) (m:=45) (z:=(-34164)) (w:=17939) p27773x2_3 p27773x3_5
private theorem p27773x0_5 : Sum (page 27773) 0 141 (-9761) := join (a:=0) (n:=64) (m:=77) (z:=6464) (w:=(-16225)) p27773x0_2 p27773x2_5
private theorem r27773 : Mixed 27773 27774 := rect_one (certify (K:=249) (blocks:=141) (s:=(-696)) (t:=(-9761)) (by decide +kernel) s27773x0_2 p27773x0_5 (by decide +kernel))
private theorem g27773 : Mixed 27774 27779 := from_sparse (skip_interval (n:=5) (w:=0x201a003202) (by decide +kernel))
private theorem s27779x0_1 : Sum (candidate 27779) 1 192 (-829) := checked (by decide +kernel)
private theorem s27779x1_2 : Sum (candidate 27779) 193 57 117 := checked (by decide +kernel)
private theorem s27779x0_2 : Sum (candidate 27779) 1 249 (-712) := join (a:=1) (n:=192) (m:=57) (z:=(-829)) (w:=117) s27779x0_1 s27779x1_2
private theorem p27779x0_1 : Sum (page 27779) 0 32 33103 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27779x1_2 : Sum (page 27779) 32 32 (-26685) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27779x0_2 : Sum (page 27779) 0 64 6418 := join (a:=0) (n:=32) (m:=32) (z:=33103) (w:=(-26685)) p27779x0_1 p27779x1_2
private theorem p27779x2_3 : Sum (page 27779) 64 32 (-34098) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27779x3_4 : Sum (page 27779) 96 32 24232 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27779x4_5 : Sum (page 27779) 128 13 (-6297) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27779x3_5 : Sum (page 27779) 96 45 17935 := join (a:=96) (n:=32) (m:=13) (z:=24232) (w:=(-6297)) p27779x3_4 p27779x4_5
private theorem p27779x2_5 : Sum (page 27779) 64 77 (-16163) := join (a:=64) (n:=32) (m:=45) (z:=(-34098)) (w:=17935) p27779x2_3 p27779x3_5
private theorem p27779x0_5 : Sum (page 27779) 0 141 (-9745) := join (a:=0) (n:=64) (m:=77) (z:=6418) (w:=(-16163)) p27779x0_2 p27779x2_5
private theorem r27779 : Mixed 27779 27780 := rect_one (certify (K:=249) (blocks:=141) (s:=(-712)) (t:=(-9745)) (by decide +kernel) s27779x0_2 p27779x0_5 (by decide +kernel))
private theorem g27779 : Mixed 27780 27791 := from_sparse (skip_interval (n:=11) (w:=0x80604128080a08288081a04) (by decide +kernel))
private theorem s27791x0_1 : Sum (candidate 27791) 1 192 (-768) := checked (by decide +kernel)
private theorem s27791x1_2 : Sum (candidate 27791) 193 57 66 := checked (by decide +kernel)
private theorem s27791x0_2 : Sum (candidate 27791) 1 249 (-702) := join (a:=1) (n:=192) (m:=57) (z:=(-768)) (w:=66) s27791x0_1 s27791x1_2
private theorem p27791x0_1 : Sum (page 27791) 0 32 33169 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27791x1_2 : Sum (page 27791) 32 32 (-26762) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27791x0_2 : Sum (page 27791) 0 64 6407 := join (a:=0) (n:=32) (m:=32) (z:=33169) (w:=(-26762)) p27791x0_1 p27791x1_2
private theorem p27791x2_3 : Sum (page 27791) 64 32 (-34065) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27791x3_4 : Sum (page 27791) 96 32 24217 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27791x4_5 : Sum (page 27791) 128 13 (-6314) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27791x3_5 : Sum (page 27791) 96 45 17903 := join (a:=96) (n:=32) (m:=13) (z:=24217) (w:=(-6314)) p27791x3_4 p27791x4_5
private theorem p27791x2_5 : Sum (page 27791) 64 77 (-16162) := join (a:=64) (n:=32) (m:=45) (z:=(-34065)) (w:=17903) p27791x2_3 p27791x3_5
private theorem p27791x0_5 : Sum (page 27791) 0 141 (-9755) := join (a:=0) (n:=64) (m:=77) (z:=6407) (w:=(-16162)) p27791x0_2 p27791x2_5
private theorem r27791 : Mixed 27791 27792 := rect_one (certify (K:=249) (blocks:=141) (s:=(-702)) (t:=(-9755)) (by decide +kernel) s27791x0_2 p27791x0_5 (by decide +kernel))
private theorem g27791 : Mixed 27792 27793 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s27793x0_1 : Sum (candidate 27793) 1 192 (-804) := checked (by decide +kernel)
private theorem s27793x1_2 : Sum (candidate 27793) 193 57 45 := checked (by decide +kernel)
private theorem s27793x0_2 : Sum (candidate 27793) 1 249 (-759) := join (a:=1) (n:=192) (m:=57) (z:=(-804)) (w:=45) s27793x0_1 s27793x1_2
private theorem p27793x0_1 : Sum (page 27793) 0 32 33177 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27793x1_2 : Sum (page 27793) 32 32 (-26668) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27793x0_2 : Sum (page 27793) 0 64 6509 := join (a:=0) (n:=32) (m:=32) (z:=33177) (w:=(-26668)) p27793x0_1 p27793x1_2
private theorem p27793x2_3 : Sum (page 27793) 64 32 (-34074) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27793x3_4 : Sum (page 27793) 96 32 24174 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27793x4_5 : Sum (page 27793) 128 13 (-6307) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27793x3_5 : Sum (page 27793) 96 45 17867 := join (a:=96) (n:=32) (m:=13) (z:=24174) (w:=(-6307)) p27793x3_4 p27793x4_5
private theorem p27793x2_5 : Sum (page 27793) 64 77 (-16207) := join (a:=64) (n:=32) (m:=45) (z:=(-34074)) (w:=17867) p27793x2_3 p27793x3_5
private theorem p27793x0_5 : Sum (page 27793) 0 141 (-9698) := join (a:=0) (n:=64) (m:=77) (z:=6509) (w:=(-16207)) p27793x0_2 p27793x2_5
private theorem r27793 : Mixed 27793 27794 := rect_one (certify (K:=249) (blocks:=141) (s:=(-759)) (t:=(-9698)) (by decide +kernel) s27793x0_2 p27793x0_5 (by decide +kernel))
private theorem g27793 : Mixed 27794 27799 := from_sparse (skip_interval (n:=5) (w:=0x2038100602) (by decide +kernel))
private theorem s27799x0_1 : Sum (candidate 27799) 1 192 (-728) := checked (by decide +kernel)
private theorem s27799x1_2 : Sum (candidate 27799) 193 57 25 := checked (by decide +kernel)
private theorem s27799x0_2 : Sum (candidate 27799) 1 249 (-703) := join (a:=1) (n:=192) (m:=57) (z:=(-728)) (w:=25) s27799x0_1 s27799x1_2
private theorem p27799x0_1 : Sum (page 27799) 0 32 33056 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27799x1_2 : Sum (page 27799) 32 32 (-26672) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27799x0_2 : Sum (page 27799) 0 64 6384 := join (a:=0) (n:=32) (m:=32) (z:=33056) (w:=(-26672)) p27799x0_1 p27799x1_2
private theorem p27799x2_3 : Sum (page 27799) 64 32 (-34028) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27799x3_4 : Sum (page 27799) 96 32 24200 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27799x4_5 : Sum (page 27799) 128 13 (-6310) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27799x3_5 : Sum (page 27799) 96 45 17890 := join (a:=96) (n:=32) (m:=13) (z:=24200) (w:=(-6310)) p27799x3_4 p27799x4_5
private theorem p27799x2_5 : Sum (page 27799) 64 77 (-16138) := join (a:=64) (n:=32) (m:=45) (z:=(-34028)) (w:=17890) p27799x2_3 p27799x3_5
private theorem p27799x0_5 : Sum (page 27799) 0 141 (-9754) := join (a:=0) (n:=64) (m:=77) (z:=6384) (w:=(-16138)) p27799x0_2 p27799x2_5
private theorem r27799 : Mixed 27799 27800 := rect_one (certify (K:=249) (blocks:=141) (s:=(-703)) (t:=(-9754)) (by decide +kernel) s27799x0_2 p27799x0_5 (by decide +kernel))
private theorem g27799 : Mixed 27800 27803 := from_sparse (skip_interval (n:=3) (w:=0x81208) (by decide +kernel))
private theorem s27803x0_1 : Sum (candidate 27803) 1 192 (-707) := checked (by decide +kernel)
private theorem s27803x1_2 : Sum (candidate 27803) 193 57 24 := checked (by decide +kernel)
private theorem s27803x0_2 : Sum (candidate 27803) 1 249 (-683) := join (a:=1) (n:=192) (m:=57) (z:=(-707)) (w:=24) s27803x0_1 s27803x1_2
private theorem p27803x0_1 : Sum (page 27803) 0 32 33120 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27803x1_2 : Sum (page 27803) 32 32 (-26713) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27803x0_2 : Sum (page 27803) 0 64 6407 := join (a:=0) (n:=32) (m:=32) (z:=33120) (w:=(-26713)) p27803x0_1 p27803x1_2
private theorem p27803x2_3 : Sum (page 27803) 64 32 (-34030) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27803x3_4 : Sum (page 27803) 96 32 24138 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27803x4_5 : Sum (page 27803) 128 13 (-6289) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27803x3_5 : Sum (page 27803) 96 45 17849 := join (a:=96) (n:=32) (m:=13) (z:=24138) (w:=(-6289)) p27803x3_4 p27803x4_5
private theorem p27803x2_5 : Sum (page 27803) 64 77 (-16181) := join (a:=64) (n:=32) (m:=45) (z:=(-34030)) (w:=17849) p27803x2_3 p27803x3_5
private theorem p27803x0_5 : Sum (page 27803) 0 141 (-9774) := join (a:=0) (n:=64) (m:=77) (z:=6407) (w:=(-16181)) p27803x0_2 p27803x2_5
private theorem r27803 : Mixed 27803 27804 := rect_one (certify (K:=249) (blocks:=141) (s:=(-683)) (t:=(-9774)) (by decide +kernel) s27803x0_2 p27803x0_5 (by decide +kernel))
private theorem g27803 : Mixed 27804 27809 := from_sparse (skip_interval (n:=5) (w:=0x20018080a04) (by decide +kernel))
private theorem s27809x0_1 : Sum (candidate 27809) 1 192 (-645) := checked (by decide +kernel)
private theorem s27809x1_2 : Sum (candidate 27809) 193 57 51 := checked (by decide +kernel)
private theorem s27809x0_2 : Sum (candidate 27809) 1 249 (-594) := join (a:=1) (n:=192) (m:=57) (z:=(-645)) (w:=51) s27809x0_1 s27809x1_2
private theorem p27809x0_1 : Sum (page 27809) 0 32 33101 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27809x1_2 : Sum (page 27809) 32 32 (-26691) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27809x0_2 : Sum (page 27809) 0 64 6410 := join (a:=0) (n:=32) (m:=32) (z:=33101) (w:=(-26691)) p27809x0_1 p27809x1_2
private theorem p27809x2_3 : Sum (page 27809) 64 32 (-34047) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27809x3_4 : Sum (page 27809) 96 32 24070 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27809x4_5 : Sum (page 27809) 128 13 (-6296) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27809x3_5 : Sum (page 27809) 96 45 17774 := join (a:=96) (n:=32) (m:=13) (z:=24070) (w:=(-6296)) p27809x3_4 p27809x4_5
private theorem p27809x2_5 : Sum (page 27809) 64 77 (-16273) := join (a:=64) (n:=32) (m:=45) (z:=(-34047)) (w:=17774) p27809x2_3 p27809x3_5
private theorem p27809x0_5 : Sum (page 27809) 0 141 (-9863) := join (a:=0) (n:=64) (m:=77) (z:=6410) (w:=(-16273)) p27809x0_2 p27809x2_5
private theorem r27809 : Mixed 27809 27810 := rect_one (certify (K:=249) (blocks:=141) (s:=(-594)) (t:=(-9863)) (by decide +kernel) s27809x0_2 p27809x0_5 (by decide +kernel))
private theorem g27809 : Mixed 27810 27817 := from_sparse (skip_interval (n:=7) (w:=0x200a02018100e02) (by decide +kernel))
private theorem s27817x0_1 : Sum (candidate 27817) 1 192 (-603) := checked (by decide +kernel)
private theorem s27817x1_2 : Sum (candidate 27817) 193 56 32 := checked (by decide +kernel)
private theorem s27817x0_2 : Sum (candidate 27817) 1 248 (-571) := join (a:=1) (n:=192) (m:=56) (z:=(-603)) (w:=32) s27817x0_1 s27817x1_2
private theorem p27817x0_1 : Sum (page 27817) 0 32 33097 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27817x1_2 : Sum (page 27817) 32 32 (-26704) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27817x0_2 : Sum (page 27817) 0 64 6393 := join (a:=0) (n:=32) (m:=32) (z:=33097) (w:=(-26704)) p27817x0_1 p27817x1_2
private theorem p27817x2_3 : Sum (page 27817) 64 32 (-34019) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27817x3_4 : Sum (page 27817) 96 32 24050 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27817x4_5 : Sum (page 27817) 128 13 (-6268) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27817x3_5 : Sum (page 27817) 96 45 17782 := join (a:=96) (n:=32) (m:=13) (z:=24050) (w:=(-6268)) p27817x3_4 p27817x4_5
private theorem p27817x2_5 : Sum (page 27817) 64 77 (-16237) := join (a:=64) (n:=32) (m:=45) (z:=(-34019)) (w:=17782) p27817x2_3 p27817x3_5
private theorem p27817x0_5 : Sum (page 27817) 0 141 (-9844) := join (a:=0) (n:=64) (m:=77) (z:=6393) (w:=(-16237)) p27817x0_2 p27817x2_5
private theorem r27817 : Mixed 27817 27818 := rect_one (certify (K:=248) (blocks:=141) (s:=(-571)) (t:=(-9844)) (by decide +kernel) s27817x0_2 p27817x0_5 (by decide +kernel))
private theorem g27817 : Mixed 27818 27823 := from_sparse (skip_interval (n:=5) (w:=0x2158101202) (by decide +kernel))
private theorem s27823x0_1 : Sum (candidate 27823) 1 192 (-627) := checked (by decide +kernel)
private theorem s27823x1_2 : Sum (candidate 27823) 193 56 34 := checked (by decide +kernel)
private theorem s27823x0_2 : Sum (candidate 27823) 1 248 (-593) := join (a:=1) (n:=192) (m:=56) (z:=(-627)) (w:=34) s27823x0_1 s27823x1_2
private theorem p27823x0_1 : Sum (page 27823) 0 32 33137 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27823x1_2 : Sum (page 27823) 32 32 (-26653) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27823x0_2 : Sum (page 27823) 0 64 6484 := join (a:=0) (n:=32) (m:=32) (z:=33137) (w:=(-26653)) p27823x0_1 p27823x1_2
private theorem p27823x2_3 : Sum (page 27823) 64 32 (-34057) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27823x3_4 : Sum (page 27823) 96 32 24041 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27823x4_5 : Sum (page 27823) 128 13 (-6290) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27823x3_5 : Sum (page 27823) 96 45 17751 := join (a:=96) (n:=32) (m:=13) (z:=24041) (w:=(-6290)) p27823x3_4 p27823x4_5
private theorem p27823x2_5 : Sum (page 27823) 64 77 (-16306) := join (a:=64) (n:=32) (m:=45) (z:=(-34057)) (w:=17751) p27823x2_3 p27823x3_5
private theorem p27823x0_5 : Sum (page 27823) 0 141 (-9822) := join (a:=0) (n:=64) (m:=77) (z:=6484) (w:=(-16306)) p27823x0_2 p27823x2_5
private theorem r27823 : Mixed 27823 27824 := rect_one (certify (K:=248) (blocks:=141) (s:=(-593)) (t:=(-9822)) (by decide +kernel) s27823x0_2 p27823x0_5 (by decide +kernel))
private theorem g27823 : Mixed 27824 27827 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s27827x0_1 : Sum (candidate 27827) 1 192 (-650) := checked (by decide +kernel)
private theorem s27827x1_2 : Sum (candidate 27827) 193 56 40 := checked (by decide +kernel)
private theorem s27827x0_2 : Sum (candidate 27827) 1 248 (-610) := join (a:=1) (n:=192) (m:=56) (z:=(-650)) (w:=40) s27827x0_1 s27827x1_2
private theorem p27827x0_1 : Sum (page 27827) 0 32 33057 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27827x1_2 : Sum (page 27827) 32 32 (-26592) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27827x0_2 : Sum (page 27827) 0 64 6465 := join (a:=0) (n:=32) (m:=32) (z:=33057) (w:=(-26592)) p27827x0_1 p27827x1_2
private theorem p27827x2_3 : Sum (page 27827) 64 32 (-34056) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27827x3_4 : Sum (page 27827) 96 32 24065 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27827x4_5 : Sum (page 27827) 128 13 (-6279) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27827x3_5 : Sum (page 27827) 96 45 17786 := join (a:=96) (n:=32) (m:=13) (z:=24065) (w:=(-6279)) p27827x3_4 p27827x4_5
private theorem p27827x2_5 : Sum (page 27827) 64 77 (-16270) := join (a:=64) (n:=32) (m:=45) (z:=(-34056)) (w:=17786) p27827x2_3 p27827x3_5
private theorem p27827x0_5 : Sum (page 27827) 0 141 (-9805) := join (a:=0) (n:=64) (m:=77) (z:=6465) (w:=(-16270)) p27827x0_2 p27827x2_5
private theorem r27827 : Mixed 27827 27828 := rect_one (certify (K:=248) (blocks:=141) (s:=(-610)) (t:=(-9805)) (by decide +kernel) s27827x0_2 p27827x0_5 (by decide +kernel))
private theorem g27827 : Mixed 27828 27847 := from_sparse (skip_interval (n:=19) (w:=0x80a04018081640038083604028081a08018082204) (by decide +kernel))
private theorem s27847x0_1 : Sum (candidate 27847) 1 192 (-788) := checked (by decide +kernel)
private theorem s27847x1_2 : Sum (candidate 27847) 193 56 100 := checked (by decide +kernel)
private theorem s27847x0_2 : Sum (candidate 27847) 1 248 (-688) := join (a:=1) (n:=192) (m:=56) (z:=(-788)) (w:=100) s27847x0_1 s27847x1_2
private theorem p27847x0_1 : Sum (page 27847) 0 32 33064 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27847x1_2 : Sum (page 27847) 32 32 (-26653) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27847x0_2 : Sum (page 27847) 0 64 6411 := join (a:=0) (n:=32) (m:=32) (z:=33064) (w:=(-26653)) p27847x0_1 p27847x1_2
private theorem p27847x2_3 : Sum (page 27847) 64 32 (-34062) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27847x3_4 : Sum (page 27847) 96 32 24199 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27847x4_5 : Sum (page 27847) 128 13 (-6275) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27847x3_5 : Sum (page 27847) 96 45 17924 := join (a:=96) (n:=32) (m:=13) (z:=24199) (w:=(-6275)) p27847x3_4 p27847x4_5
private theorem p27847x2_5 : Sum (page 27847) 64 77 (-16138) := join (a:=64) (n:=32) (m:=45) (z:=(-34062)) (w:=17924) p27847x2_3 p27847x3_5
private theorem p27847x0_5 : Sum (page 27847) 0 141 (-9727) := join (a:=0) (n:=64) (m:=77) (z:=6411) (w:=(-16138)) p27847x0_2 p27847x2_5
private theorem r27847 : Mixed 27847 27848 := rect_one (certify (K:=248) (blocks:=141) (s:=(-688)) (t:=(-9727)) (by decide +kernel) s27847x0_2 p27847x0_5 (by decide +kernel))
private theorem g27847 : Mixed 27848 27851 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s27851x0_1 : Sum (candidate 27851) 1 192 (-795) := checked (by decide +kernel)
private theorem s27851x1_2 : Sum (candidate 27851) 193 56 101 := checked (by decide +kernel)
private theorem s27851x0_2 : Sum (candidate 27851) 1 248 (-694) := join (a:=1) (n:=192) (m:=56) (z:=(-795)) (w:=101) s27851x0_1 s27851x1_2
private theorem p27851x0_1 : Sum (page 27851) 0 32 33017 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27851x1_2 : Sum (page 27851) 32 32 (-26608) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27851x0_2 : Sum (page 27851) 0 64 6409 := join (a:=0) (n:=32) (m:=32) (z:=33017) (w:=(-26608)) p27851x0_1 p27851x1_2
private theorem p27851x2_3 : Sum (page 27851) 64 32 (-34067) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27851x3_4 : Sum (page 27851) 96 32 24199 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27851x4_5 : Sum (page 27851) 128 13 (-6262) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27851x3_5 : Sum (page 27851) 96 45 17937 := join (a:=96) (n:=32) (m:=13) (z:=24199) (w:=(-6262)) p27851x3_4 p27851x4_5
private theorem p27851x2_5 : Sum (page 27851) 64 77 (-16130) := join (a:=64) (n:=32) (m:=45) (z:=(-34067)) (w:=17937) p27851x2_3 p27851x3_5
private theorem p27851x0_5 : Sum (page 27851) 0 141 (-9721) := join (a:=0) (n:=64) (m:=77) (z:=6409) (w:=(-16130)) p27851x0_2 p27851x2_5
private theorem r27851 : Mixed 27851 27852 := rect_one (certify (K:=248) (blocks:=141) (s:=(-694)) (t:=(-9721)) (by decide +kernel) s27851x0_2 p27851x0_5 (by decide +kernel))
private theorem g27851 : Mixed 27852 27883 := from_sparse (skip_interval (n:=31) (w:=0x86208018087a043e8081220178083a04018080a0805808060406808b210048080e04) (by decide +kernel))
private theorem s27883x0_1 : Sum (candidate 27883) 1 192 (-861) := checked (by decide +kernel)
private theorem s27883x1_2 : Sum (candidate 27883) 193 56 118 := checked (by decide +kernel)
private theorem s27883x0_2 : Sum (candidate 27883) 1 248 (-743) := join (a:=1) (n:=192) (m:=56) (z:=(-861)) (w:=118) s27883x0_1 s27883x1_2
private theorem p27883x0_1 : Sum (page 27883) 0 32 33014 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27883x1_2 : Sum (page 27883) 32 32 (-26593) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27883x0_2 : Sum (page 27883) 0 64 6421 := join (a:=0) (n:=32) (m:=32) (z:=33014) (w:=(-26593)) p27883x0_1 p27883x1_2
private theorem p27883x2_3 : Sum (page 27883) 64 32 (-33965) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27883x3_4 : Sum (page 27883) 96 32 24130 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27883x4_5 : Sum (page 27883) 128 13 (-6258) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27883x3_5 : Sum (page 27883) 96 45 17872 := join (a:=96) (n:=32) (m:=13) (z:=24130) (w:=(-6258)) p27883x3_4 p27883x4_5
private theorem p27883x2_5 : Sum (page 27883) 64 77 (-16093) := join (a:=64) (n:=32) (m:=45) (z:=(-33965)) (w:=17872) p27883x2_3 p27883x3_5
private theorem p27883x0_5 : Sum (page 27883) 0 141 (-9672) := join (a:=0) (n:=64) (m:=77) (z:=6421) (w:=(-16093)) p27883x0_2 p27883x2_5
private theorem r27883 : Mixed 27883 27884 := rect_one (certify (K:=248) (blocks:=141) (s:=(-743)) (t:=(-9672)) (by decide +kernel) s27883x0_2 p27883x0_5 (by decide +kernel))
private theorem g27883 : Mixed 27884 27889 := from_sparse (skip_interval (n:=5) (w:=0x10278080604) (by decide +kernel))
private theorem s27889x0_1 : Sum (candidate 27889) 1 192 (-769) := checked (by decide +kernel)
private theorem s27889x1_2 : Sum (candidate 27889) 193 56 79 := checked (by decide +kernel)
private theorem s27889x0_2 : Sum (candidate 27889) 1 248 (-690) := join (a:=1) (n:=192) (m:=56) (z:=(-769)) (w:=79) s27889x0_1 s27889x1_2
private theorem p27889x0_1 : Sum (page 27889) 0 32 33059 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27889x1_2 : Sum (page 27889) 32 32 (-26573) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27889x0_2 : Sum (page 27889) 0 64 6486 := join (a:=0) (n:=32) (m:=32) (z:=33059) (w:=(-26573)) p27889x0_1 p27889x1_2
private theorem p27889x2_3 : Sum (page 27889) 64 32 (-34013) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27889x3_4 : Sum (page 27889) 96 32 24086 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27889x4_5 : Sum (page 27889) 128 13 (-6284) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27889x3_5 : Sum (page 27889) 96 45 17802 := join (a:=96) (n:=32) (m:=13) (z:=24086) (w:=(-6284)) p27889x3_4 p27889x4_5
private theorem p27889x2_5 : Sum (page 27889) 64 77 (-16211) := join (a:=64) (n:=32) (m:=45) (z:=(-34013)) (w:=17802) p27889x2_3 p27889x3_5
private theorem p27889x0_5 : Sum (page 27889) 0 141 (-9725) := join (a:=0) (n:=64) (m:=77) (z:=6486) (w:=(-16211)) p27889x0_2 p27889x2_5
private theorem r27889 : Mixed 27889 27890 := rect_one (certify (K:=248) (blocks:=141) (s:=(-690)) (t:=(-9725)) (by decide +kernel) s27889x0_2 p27889x0_5 (by decide +kernel))
private theorem g27889 : Mixed 27890 27893 := from_sparse (skip_interval (n:=3) (w:=0x103602) (by decide +kernel))
private theorem s27893x0_1 : Sum (candidate 27893) 1 192 (-720) := checked (by decide +kernel)
private theorem s27893x1_2 : Sum (candidate 27893) 193 56 93 := checked (by decide +kernel)
private theorem s27893x0_2 : Sum (candidate 27893) 1 248 (-627) := join (a:=1) (n:=192) (m:=56) (z:=(-720)) (w:=93) s27893x0_1 s27893x1_2
private theorem p27893x0_1 : Sum (page 27893) 0 32 32958 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27893x1_2 : Sum (page 27893) 32 32 (-26530) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27893x0_2 : Sum (page 27893) 0 64 6428 := join (a:=0) (n:=32) (m:=32) (z:=32958) (w:=(-26530)) p27893x0_1 p27893x1_2
private theorem p27893x2_3 : Sum (page 27893) 64 32 (-33970) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27893x3_4 : Sum (page 27893) 96 32 24046 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27893x4_5 : Sum (page 27893) 128 13 (-6292) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27893x3_5 : Sum (page 27893) 96 45 17754 := join (a:=96) (n:=32) (m:=13) (z:=24046) (w:=(-6292)) p27893x3_4 p27893x4_5
private theorem p27893x2_5 : Sum (page 27893) 64 77 (-16216) := join (a:=64) (n:=32) (m:=45) (z:=(-33970)) (w:=17754) p27893x2_3 p27893x3_5
private theorem p27893x0_5 : Sum (page 27893) 0 141 (-9788) := join (a:=0) (n:=64) (m:=77) (z:=6428) (w:=(-16216)) p27893x0_2 p27893x2_5
private theorem r27893 : Mixed 27893 27894 := rect_one (certify (K:=248) (blocks:=141) (s:=(-627)) (t:=(-9788)) (by decide +kernel) s27893x0_2 p27893x0_5 (by decide +kernel))
private theorem g27893 : Mixed 27894 27901 := from_sparse (skip_interval (n:=7) (w:=0x102e02018200a02) (by decide +kernel))
private theorem s27901x0_1 : Sum (candidate 27901) 1 192 (-620) := checked (by decide +kernel)
private theorem s27901x1_2 : Sum (candidate 27901) 193 56 56 := checked (by decide +kernel)
private theorem s27901x0_2 : Sum (candidate 27901) 1 248 (-564) := join (a:=1) (n:=192) (m:=56) (z:=(-620)) (w:=56) s27901x0_1 s27901x1_2
private theorem p27901x0_1 : Sum (page 27901) 0 32 33065 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27901x1_2 : Sum (page 27901) 32 32 (-26665) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27901x0_2 : Sum (page 27901) 0 64 6400 := join (a:=0) (n:=32) (m:=32) (z:=33065) (w:=(-26665)) p27901x0_1 p27901x1_2
private theorem p27901x2_3 : Sum (page 27901) 64 32 (-33938) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27901x3_4 : Sum (page 27901) 96 32 23985 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27901x4_5 : Sum (page 27901) 128 13 (-6298) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27901x3_5 : Sum (page 27901) 96 45 17687 := join (a:=96) (n:=32) (m:=13) (z:=23985) (w:=(-6298)) p27901x3_4 p27901x4_5
private theorem p27901x2_5 : Sum (page 27901) 64 77 (-16251) := join (a:=64) (n:=32) (m:=45) (z:=(-33938)) (w:=17687) p27901x2_3 p27901x3_5
private theorem p27901x0_5 : Sum (page 27901) 0 141 (-9851) := join (a:=0) (n:=64) (m:=77) (z:=6400) (w:=(-16251)) p27901x0_2 p27901x2_5
private theorem r27901 : Mixed 27901 27902 := rect_one (certify (K:=248) (blocks:=141) (s:=(-564)) (t:=(-9851)) (by decide +kernel) s27901x0_2 p27901x0_5 (by decide +kernel))
private theorem g27901 : Mixed 27902 27917 := from_sparse (skip_interval (n:=15) (w:=0x100602338201a02048101602029b40602) (by decide +kernel))
private theorem s27917x0_1 : Sum (candidate 27917) 1 192 (-687) := checked (by decide +kernel)
private theorem s27917x1_2 : Sum (candidate 27917) 193 56 94 := checked (by decide +kernel)
private theorem s27917x0_2 : Sum (candidate 27917) 1 248 (-593) := join (a:=1) (n:=192) (m:=56) (z:=(-687)) (w:=94) s27917x0_1 s27917x1_2
private theorem p27917x0_1 : Sum (page 27917) 0 32 33022 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27917x1_2 : Sum (page 27917) 32 32 (-26596) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27917x0_2 : Sum (page 27917) 0 64 6426 := join (a:=0) (n:=32) (m:=32) (z:=33022) (w:=(-26596)) p27917x0_1 p27917x1_2
private theorem p27917x2_3 : Sum (page 27917) 64 32 (-34010) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27917x3_4 : Sum (page 27917) 96 32 24030 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27917x4_5 : Sum (page 27917) 128 13 (-6268) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27917x3_5 : Sum (page 27917) 96 45 17762 := join (a:=96) (n:=32) (m:=13) (z:=24030) (w:=(-6268)) p27917x3_4 p27917x4_5
private theorem p27917x2_5 : Sum (page 27917) 64 77 (-16248) := join (a:=64) (n:=32) (m:=45) (z:=(-34010)) (w:=17762) p27917x2_3 p27917x3_5
private theorem p27917x0_5 : Sum (page 27917) 0 141 (-9822) := join (a:=0) (n:=64) (m:=77) (z:=6426) (w:=(-16248)) p27917x0_2 p27917x2_5
private theorem r27917 : Mixed 27917 27918 := rect_one (certify (K:=248) (blocks:=141) (s:=(-593)) (t:=(-9822)) (by decide +kernel) s27917x0_2 p27917x0_5 (by decide +kernel))
private theorem g27917 : Mixed 27918 27919 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s27919x0_1 : Sum (candidate 27919) 1 192 (-690) := checked (by decide +kernel)
private theorem s27919x1_2 : Sum (candidate 27919) 193 56 93 := checked (by decide +kernel)
private theorem s27919x0_2 : Sum (candidate 27919) 1 248 (-597) := join (a:=1) (n:=192) (m:=56) (z:=(-690)) (w:=93) s27919x0_1 s27919x1_2
private theorem p27919x0_1 : Sum (page 27919) 0 32 32987 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27919x1_2 : Sum (page 27919) 32 32 (-26611) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27919x0_2 : Sum (page 27919) 0 64 6376 := join (a:=0) (n:=32) (m:=32) (z:=32987) (w:=(-26611)) p27919x0_1 p27919x1_2
private theorem p27919x2_3 : Sum (page 27919) 64 32 (-33994) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27919x3_4 : Sum (page 27919) 96 32 24054 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27919x4_5 : Sum (page 27919) 128 13 (-6254) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27919x3_5 : Sum (page 27919) 96 45 17800 := join (a:=96) (n:=32) (m:=13) (z:=24054) (w:=(-6254)) p27919x3_4 p27919x4_5
private theorem p27919x2_5 : Sum (page 27919) 64 77 (-16194) := join (a:=64) (n:=32) (m:=45) (z:=(-33994)) (w:=17800) p27919x2_3 p27919x3_5
private theorem p27919x0_5 : Sum (page 27919) 0 141 (-9818) := join (a:=0) (n:=64) (m:=77) (z:=6376) (w:=(-16194)) p27919x0_2 p27919x2_5
private theorem r27919 : Mixed 27919 27920 := rect_one (certify (K:=248) (blocks:=141) (s:=(-597)) (t:=(-9818)) (by decide +kernel) s27919x0_2 p27919x0_5 (by decide +kernel))
private theorem g27919 : Mixed 27920 27941 := from_sparse (skip_interval (n:=21) (w:=0x4018080e20028080604088081608048083204038080610) (by decide +kernel))
private theorem s27941x0_1 : Sum (candidate 27941) 1 192 (-817) := checked (by decide +kernel)
private theorem s27941x1_2 : Sum (candidate 27941) 193 55 8 := checked (by decide +kernel)
private theorem s27941x0_2 : Sum (candidate 27941) 1 247 (-809) := join (a:=1) (n:=192) (m:=55) (z:=(-817)) (w:=8) s27941x0_1 s27941x1_2
private theorem p27941x0_1 : Sum (page 27941) 0 32 32951 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27941x1_2 : Sum (page 27941) 32 32 (-26549) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27941x0_2 : Sum (page 27941) 0 64 6402 := join (a:=0) (n:=32) (m:=32) (z:=32951) (w:=(-26549)) p27941x0_1 p27941x1_2
private theorem p27941x2_3 : Sum (page 27941) 64 32 (-33855) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27941x3_4 : Sum (page 27941) 96 32 24126 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27941x4_5 : Sum (page 27941) 128 13 (-6237) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p27941x3_5 : Sum (page 27941) 96 45 17889 := join (a:=96) (n:=32) (m:=13) (z:=24126) (w:=(-6237)) p27941x3_4 p27941x4_5
private theorem p27941x2_5 : Sum (page 27941) 64 77 (-15966) := join (a:=64) (n:=32) (m:=45) (z:=(-33855)) (w:=17889) p27941x2_3 p27941x3_5
private theorem p27941x0_5 : Sum (page 27941) 0 141 (-9564) := join (a:=0) (n:=64) (m:=77) (z:=6402) (w:=(-15966)) p27941x0_2 p27941x2_5
private theorem r27941 : Mixed 27941 27942 := rect_one (certify (K:=247) (blocks:=141) (s:=(-809)) (t:=(-9564)) (by decide +kernel) s27941x0_2 p27941x0_5 (by decide +kernel))
private theorem g27941 : Mixed 27942 27943 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem h0_1 : Mixed 27479 27480 := r27479
private theorem h1_2 : Mixed 27480 27481 := g27479
private theorem h2_3 : Mixed 27481 27482 := r27481
private theorem h1_3 : Mixed 27480 27482 := mixed_join (b:=27481) h1_2 h2_3
private theorem h0_3 : Mixed 27479 27482 := mixed_join (b:=27480) h0_1 h1_3
private theorem h3_4 : Mixed 27482 27487 := g27481
private theorem h4_5 : Mixed 27487 27488 := r27487
private theorem h5_6 : Mixed 27488 27509 := g27487
private theorem h4_6 : Mixed 27487 27509 := mixed_join (b:=27488) h4_5 h5_6
private theorem h3_6 : Mixed 27482 27509 := mixed_join (b:=27487) h3_4 h4_6
private theorem h0_6 : Mixed 27479 27509 := mixed_join (b:=27482) h0_3 h3_6
private theorem h6_7 : Mixed 27509 27510 := r27509
private theorem h7_8 : Mixed 27510 27527 := g27509
private theorem h8_9 : Mixed 27527 27528 := r27527
private theorem h7_9 : Mixed 27510 27528 := mixed_join (b:=27527) h7_8 h8_9
private theorem h6_9 : Mixed 27509 27528 := mixed_join (b:=27510) h6_7 h7_9
private theorem h9_10 : Mixed 27528 27529 := g27527
private theorem h10_11 : Mixed 27529 27530 := r27529
private theorem h11_12 : Mixed 27530 27539 := g27529
private theorem h10_12 : Mixed 27529 27539 := mixed_join (b:=27530) h10_11 h11_12
private theorem h9_12 : Mixed 27528 27539 := mixed_join (b:=27529) h9_10 h10_12
private theorem h6_12 : Mixed 27509 27539 := mixed_join (b:=27528) h6_9 h9_12
private theorem h0_12 : Mixed 27479 27539 := mixed_join (b:=27509) h0_6 h6_12
private theorem h12_13 : Mixed 27539 27540 := r27539
private theorem h13_14 : Mixed 27540 27541 := g27539
private theorem h14_15 : Mixed 27541 27542 := r27541
private theorem h13_15 : Mixed 27540 27542 := mixed_join (b:=27541) h13_14 h14_15
private theorem h12_15 : Mixed 27539 27542 := mixed_join (b:=27540) h12_13 h13_15
private theorem h15_16 : Mixed 27542 27551 := g27541
private theorem h16_17 : Mixed 27551 27552 := r27551
private theorem h17_18 : Mixed 27552 27581 := g27551
private theorem h16_18 : Mixed 27551 27581 := mixed_join (b:=27552) h16_17 h17_18
private theorem h15_18 : Mixed 27542 27581 := mixed_join (b:=27551) h15_16 h16_18
private theorem h12_18 : Mixed 27539 27581 := mixed_join (b:=27542) h12_15 h15_18
private theorem h18_19 : Mixed 27581 27582 := r27581
private theorem h19_20 : Mixed 27582 27583 := g27581
private theorem h20_21 : Mixed 27583 27584 := r27583
private theorem h19_21 : Mixed 27582 27584 := mixed_join (b:=27583) h19_20 h20_21
private theorem h18_21 : Mixed 27581 27584 := mixed_join (b:=27582) h18_19 h19_21
private theorem h21_22 : Mixed 27584 27611 := g27583
private theorem h22_23 : Mixed 27611 27612 := r27611
private theorem h23_24 : Mixed 27612 27617 := g27611
private theorem h22_24 : Mixed 27611 27617 := mixed_join (b:=27612) h22_23 h23_24
private theorem h21_24 : Mixed 27584 27617 := mixed_join (b:=27611) h21_22 h22_24
private theorem h18_24 : Mixed 27581 27617 := mixed_join (b:=27584) h18_21 h21_24
private theorem h12_24 : Mixed 27539 27617 := mixed_join (b:=27581) h12_18 h18_24
private theorem h0_24 : Mixed 27479 27617 := mixed_join (b:=27539) h0_12 h12_24
private theorem h24_25 : Mixed 27617 27618 := r27617
private theorem h25_26 : Mixed 27618 27631 := g27617
private theorem h26_27 : Mixed 27631 27632 := r27631
private theorem h25_27 : Mixed 27618 27632 := mixed_join (b:=27631) h25_26 h26_27
private theorem h24_27 : Mixed 27617 27632 := mixed_join (b:=27618) h24_25 h25_27
private theorem h27_28 : Mixed 27632 27647 := g27631
private theorem h28_29 : Mixed 27647 27648 := r27647
private theorem h29_30 : Mixed 27648 27653 := g27647
private theorem h28_30 : Mixed 27647 27653 := mixed_join (b:=27648) h28_29 h29_30
private theorem h27_30 : Mixed 27632 27653 := mixed_join (b:=27647) h27_28 h28_30
private theorem h24_30 : Mixed 27617 27653 := mixed_join (b:=27632) h24_27 h27_30
private theorem h30_31 : Mixed 27653 27654 := r27653
private theorem h31_32 : Mixed 27654 27673 := g27653
private theorem h32_33 : Mixed 27673 27674 := r27673
private theorem h31_33 : Mixed 27654 27674 := mixed_join (b:=27673) h31_32 h32_33
private theorem h30_33 : Mixed 27653 27674 := mixed_join (b:=27654) h30_31 h31_33
private theorem h33_34 : Mixed 27674 27689 := g27673
private theorem h34_35 : Mixed 27689 27690 := r27689
private theorem h35_36 : Mixed 27690 27691 := g27689
private theorem h34_36 : Mixed 27689 27691 := mixed_join (b:=27690) h34_35 h35_36
private theorem h33_36 : Mixed 27674 27691 := mixed_join (b:=27689) h33_34 h34_36
private theorem h30_36 : Mixed 27653 27691 := mixed_join (b:=27674) h30_33 h33_36
private theorem h24_36 : Mixed 27617 27691 := mixed_join (b:=27653) h24_30 h30_36
private theorem h36_37 : Mixed 27691 27692 := r27691
private theorem h37_38 : Mixed 27692 27697 := g27691
private theorem h38_39 : Mixed 27697 27698 := r27697
private theorem h37_39 : Mixed 27692 27698 := mixed_join (b:=27697) h37_38 h38_39
private theorem h36_39 : Mixed 27691 27698 := mixed_join (b:=27692) h36_37 h37_39
private theorem h39_40 : Mixed 27698 27701 := g27697
private theorem h40_41 : Mixed 27701 27702 := r27701
private theorem h41_42 : Mixed 27702 27733 := g27701
private theorem h40_42 : Mixed 27701 27733 := mixed_join (b:=27702) h40_41 h41_42
private theorem h39_42 : Mixed 27698 27733 := mixed_join (b:=27701) h39_40 h40_42
private theorem h36_42 : Mixed 27691 27733 := mixed_join (b:=27698) h36_39 h39_42
private theorem h42_43 : Mixed 27733 27734 := r27733
private theorem h43_44 : Mixed 27734 27737 := g27733
private theorem h44_45 : Mixed 27737 27738 := r27737
private theorem h43_45 : Mixed 27734 27738 := mixed_join (b:=27737) h43_44 h44_45
private theorem h42_45 : Mixed 27733 27738 := mixed_join (b:=27734) h42_43 h43_45
private theorem h45_46 : Mixed 27738 27739 := g27737
private theorem h46_47 : Mixed 27739 27740 := r27739
private theorem h47_48 : Mixed 27740 27743 := g27739
private theorem h46_48 : Mixed 27739 27743 := mixed_join (b:=27740) h46_47 h47_48
private theorem h45_48 : Mixed 27738 27743 := mixed_join (b:=27739) h45_46 h46_48
private theorem h42_48 : Mixed 27733 27743 := mixed_join (b:=27738) h42_45 h45_48
private theorem h36_48 : Mixed 27691 27743 := mixed_join (b:=27733) h36_42 h42_48
private theorem h24_48 : Mixed 27617 27743 := mixed_join (b:=27691) h24_36 h36_48
private theorem h0_48 : Mixed 27479 27743 := mixed_join (b:=27617) h0_24 h24_48
private theorem h48_49 : Mixed 27743 27744 := r27743
private theorem h49_50 : Mixed 27744 27749 := g27743
private theorem h50_51 : Mixed 27749 27750 := r27749
private theorem h49_51 : Mixed 27744 27750 := mixed_join (b:=27749) h49_50 h50_51
private theorem h48_51 : Mixed 27743 27750 := mixed_join (b:=27744) h48_49 h49_51
private theorem h51_52 : Mixed 27750 27751 := g27749
private theorem h52_53 : Mixed 27751 27752 := r27751
private theorem h53_54 : Mixed 27752 27763 := g27751
private theorem h52_54 : Mixed 27751 27763 := mixed_join (b:=27752) h52_53 h53_54
private theorem h51_54 : Mixed 27750 27763 := mixed_join (b:=27751) h51_52 h52_54
private theorem h48_54 : Mixed 27743 27763 := mixed_join (b:=27750) h48_51 h51_54
private theorem h54_55 : Mixed 27763 27764 := r27763
private theorem h55_56 : Mixed 27764 27767 := g27763
private theorem h56_57 : Mixed 27767 27768 := r27767
private theorem h55_57 : Mixed 27764 27768 := mixed_join (b:=27767) h55_56 h56_57
private theorem h54_57 : Mixed 27763 27768 := mixed_join (b:=27764) h54_55 h55_57
private theorem h57_58 : Mixed 27768 27773 := g27767
private theorem h58_59 : Mixed 27773 27774 := r27773
private theorem h59_60 : Mixed 27774 27779 := g27773
private theorem h58_60 : Mixed 27773 27779 := mixed_join (b:=27774) h58_59 h59_60
private theorem h57_60 : Mixed 27768 27779 := mixed_join (b:=27773) h57_58 h58_60
private theorem h54_60 : Mixed 27763 27779 := mixed_join (b:=27768) h54_57 h57_60
private theorem h48_60 : Mixed 27743 27779 := mixed_join (b:=27763) h48_54 h54_60
private theorem h60_61 : Mixed 27779 27780 := r27779
private theorem h61_62 : Mixed 27780 27791 := g27779
private theorem h62_63 : Mixed 27791 27792 := r27791
private theorem h61_63 : Mixed 27780 27792 := mixed_join (b:=27791) h61_62 h62_63
private theorem h60_63 : Mixed 27779 27792 := mixed_join (b:=27780) h60_61 h61_63
private theorem h63_64 : Mixed 27792 27793 := g27791
private theorem h64_65 : Mixed 27793 27794 := r27793
private theorem h65_66 : Mixed 27794 27799 := g27793
private theorem h64_66 : Mixed 27793 27799 := mixed_join (b:=27794) h64_65 h65_66
private theorem h63_66 : Mixed 27792 27799 := mixed_join (b:=27793) h63_64 h64_66
private theorem h60_66 : Mixed 27779 27799 := mixed_join (b:=27792) h60_63 h63_66
private theorem h66_67 : Mixed 27799 27800 := r27799
private theorem h67_68 : Mixed 27800 27803 := g27799
private theorem h68_69 : Mixed 27803 27804 := r27803
private theorem h67_69 : Mixed 27800 27804 := mixed_join (b:=27803) h67_68 h68_69
private theorem h66_69 : Mixed 27799 27804 := mixed_join (b:=27800) h66_67 h67_69
private theorem h69_70 : Mixed 27804 27809 := g27803
private theorem h70_71 : Mixed 27809 27810 := r27809
private theorem h71_72 : Mixed 27810 27817 := g27809
private theorem h70_72 : Mixed 27809 27817 := mixed_join (b:=27810) h70_71 h71_72
private theorem h69_72 : Mixed 27804 27817 := mixed_join (b:=27809) h69_70 h70_72
private theorem h66_72 : Mixed 27799 27817 := mixed_join (b:=27804) h66_69 h69_72
private theorem h60_72 : Mixed 27779 27817 := mixed_join (b:=27799) h60_66 h66_72
private theorem h48_72 : Mixed 27743 27817 := mixed_join (b:=27779) h48_60 h60_72
private theorem h72_73 : Mixed 27817 27818 := r27817
private theorem h73_74 : Mixed 27818 27823 := g27817
private theorem h74_75 : Mixed 27823 27824 := r27823
private theorem h73_75 : Mixed 27818 27824 := mixed_join (b:=27823) h73_74 h74_75
private theorem h72_75 : Mixed 27817 27824 := mixed_join (b:=27818) h72_73 h73_75
private theorem h75_76 : Mixed 27824 27827 := g27823
private theorem h76_77 : Mixed 27827 27828 := r27827
private theorem h77_78 : Mixed 27828 27847 := g27827
private theorem h76_78 : Mixed 27827 27847 := mixed_join (b:=27828) h76_77 h77_78
private theorem h75_78 : Mixed 27824 27847 := mixed_join (b:=27827) h75_76 h76_78
private theorem h72_78 : Mixed 27817 27847 := mixed_join (b:=27824) h72_75 h75_78
private theorem h78_79 : Mixed 27847 27848 := r27847
private theorem h79_80 : Mixed 27848 27851 := g27847
private theorem h80_81 : Mixed 27851 27852 := r27851
private theorem h79_81 : Mixed 27848 27852 := mixed_join (b:=27851) h79_80 h80_81
private theorem h78_81 : Mixed 27847 27852 := mixed_join (b:=27848) h78_79 h79_81
private theorem h81_82 : Mixed 27852 27883 := g27851
private theorem h82_83 : Mixed 27883 27884 := r27883
private theorem h83_84 : Mixed 27884 27889 := g27883
private theorem h82_84 : Mixed 27883 27889 := mixed_join (b:=27884) h82_83 h83_84
private theorem h81_84 : Mixed 27852 27889 := mixed_join (b:=27883) h81_82 h82_84
private theorem h78_84 : Mixed 27847 27889 := mixed_join (b:=27852) h78_81 h81_84
private theorem h72_84 : Mixed 27817 27889 := mixed_join (b:=27847) h72_78 h78_84
private theorem h84_85 : Mixed 27889 27890 := r27889
private theorem h85_86 : Mixed 27890 27893 := g27889
private theorem h86_87 : Mixed 27893 27894 := r27893
private theorem h85_87 : Mixed 27890 27894 := mixed_join (b:=27893) h85_86 h86_87
private theorem h84_87 : Mixed 27889 27894 := mixed_join (b:=27890) h84_85 h85_87
private theorem h87_88 : Mixed 27894 27901 := g27893
private theorem h88_89 : Mixed 27901 27902 := r27901
private theorem h89_90 : Mixed 27902 27917 := g27901
private theorem h88_90 : Mixed 27901 27917 := mixed_join (b:=27902) h88_89 h89_90
private theorem h87_90 : Mixed 27894 27917 := mixed_join (b:=27901) h87_88 h88_90
private theorem h84_90 : Mixed 27889 27917 := mixed_join (b:=27894) h84_87 h87_90
private theorem h90_91 : Mixed 27917 27918 := r27917
private theorem h91_92 : Mixed 27918 27919 := g27917
private theorem h92_93 : Mixed 27919 27920 := r27919
private theorem h91_93 : Mixed 27918 27920 := mixed_join (b:=27919) h91_92 h92_93
private theorem h90_93 : Mixed 27917 27920 := mixed_join (b:=27918) h90_91 h91_93
private theorem h93_94 : Mixed 27920 27941 := g27919
private theorem h94_95 : Mixed 27941 27942 := r27941
private theorem h95_96 : Mixed 27942 27943 := g27941
private theorem h94_96 : Mixed 27941 27943 := mixed_join (b:=27942) h94_95 h95_96
private theorem h93_96 : Mixed 27920 27943 := mixed_join (b:=27941) h93_94 h94_96
private theorem h90_96 : Mixed 27917 27943 := mixed_join (b:=27920) h90_93 h93_96
private theorem h84_96 : Mixed 27889 27943 := mixed_join (b:=27917) h84_90 h90_96
private theorem h72_96 : Mixed 27817 27943 := mixed_join (b:=27889) h72_84 h84_96
private theorem h48_96 : Mixed 27743 27943 := mixed_join (b:=27817) h48_72 h72_96
private theorem h0_96 : Mixed 27479 27943 := mixed_join (b:=27743) h0_48 h48_96
public theorem rows : Mixed 27479 27943 := h0_96
end ButheNumeric.Rect.RectGroup064
