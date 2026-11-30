module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup201
private theorem s99401x0_1 : Sum (candidate 99401) 1 130 (-454) := checked (by decide +kernel)
private theorem p99401x0_1 : Sum (page 99401) 0 32 9255 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99401x1_2 : Sum (page 99401) 32 32 (-7462) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99401x2_3 : Sum (page 99401) 64 11 1002 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99401x1_3 : Sum (page 99401) 32 43 (-6460) := join (a:=32) (n:=32) (m:=11) (z:=(-7462)) (w:=1002) p99401x1_2 p99401x2_3
private theorem p99401x0_3 : Sum (page 99401) 0 75 2795 := join (a:=0) (n:=32) (m:=43) (z:=9255) (w:=(-6460)) p99401x0_1 p99401x1_3
private theorem r99401 : Mixed 99401 99402 := rect_one (certify (K:=130) (blocks:=75) (s:=(-454)) (t:=2795) (by decide +kernel) s99401x0_1 p99401x0_3 (by decide +kernel))
private theorem g99401 : Mixed 99402 99409 := from_sparse (skip_interval (n:=7) (w:=0x400e0204810d602) (by decide +kernel))
private theorem s99409x0_1 : Sum (candidate 99409) 1 130 (-471) := checked (by decide +kernel)
private theorem p99409x0_1 : Sum (page 99409) 0 32 9274 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99409x1_2 : Sum (page 99409) 32 32 (-7454) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99409x2_3 : Sum (page 99409) 64 11 992 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99409x1_3 : Sum (page 99409) 32 43 (-6462) := join (a:=32) (n:=32) (m:=11) (z:=(-7454)) (w:=992) p99409x1_2 p99409x2_3
private theorem p99409x0_3 : Sum (page 99409) 0 75 2812 := join (a:=0) (n:=32) (m:=43) (z:=9274) (w:=(-6462)) p99409x0_1 p99409x1_3
private theorem r99409 : Mixed 99409 99410 := rect_one (certify (K:=130) (blocks:=75) (s:=(-471)) (t:=2812) (by decide +kernel) s99409x0_1 p99409x0_3 (by decide +kernel))
private theorem g99409 : Mixed 99410 99431 := from_sparse (skip_interval (n:=21) (w:=0x20181026020c8801202188104a02018200a022c8100602) (by decide +kernel))
private theorem s99431x0_1 : Sum (candidate 99431) 1 130 (-425) := checked (by decide +kernel)
private theorem p99431x0_1 : Sum (page 99431) 0 32 9200 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99431x1_2 : Sum (page 99431) 32 32 (-7430) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99431x2_3 : Sum (page 99431) 64 11 996 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99431x1_3 : Sum (page 99431) 32 43 (-6434) := join (a:=32) (n:=32) (m:=11) (z:=(-7430)) (w:=996) p99431x1_2 p99431x2_3
private theorem p99431x0_3 : Sum (page 99431) 0 75 2766 := join (a:=0) (n:=32) (m:=43) (z:=9200) (w:=(-6434)) p99431x0_1 p99431x1_3
private theorem r99431 : Mixed 99431 99432 := rect_one (certify (K:=130) (blocks:=75) (s:=(-425)) (t:=2766) (by decide +kernel) s99431x0_1 p99431x0_3 (by decide +kernel))
private theorem g99431 : Mixed 99432 99439 := from_sparse (skip_interval (n:=7) (w:=0x81a04018082208) (by decide +kernel))
private theorem s99439x0_1 : Sum (candidate 99439) 1 130 (-413) := checked (by decide +kernel)
private theorem p99439x0_1 : Sum (page 99439) 0 32 9217 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99439x1_2 : Sum (page 99439) 32 32 (-7464) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99439x2_3 : Sum (page 99439) 64 11 1001 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99439x1_3 : Sum (page 99439) 32 43 (-6463) := join (a:=32) (n:=32) (m:=11) (z:=(-7464)) (w:=1001) p99439x1_2 p99439x2_3
private theorem p99439x0_3 : Sum (page 99439) 0 75 2754 := join (a:=0) (n:=32) (m:=43) (z:=9217) (w:=(-6463)) p99439x0_1 p99439x1_3
private theorem r99439 : Mixed 99439 99440 := rect_one (certify (K:=130) (blocks:=75) (s:=(-413)) (t:=2754) (by decide +kernel) s99439x0_1 p99439x0_3 (by decide +kernel))
private theorem g99439 : Mixed 99440 99469 := from_sparse (skip_interval (n:=29) (w:=0x4088080608038089e040480a1e80028080604058080e08018080a048a8083610) (by decide +kernel))
private theorem s99469x0_1 : Sum (candidate 99469) 1 130 (-440) := checked (by decide +kernel)
private theorem p99469x0_1 : Sum (page 99469) 0 32 9238 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99469x1_2 : Sum (page 99469) 32 32 (-7483) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99469x2_3 : Sum (page 99469) 64 11 1026 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99469x1_3 : Sum (page 99469) 32 43 (-6457) := join (a:=32) (n:=32) (m:=11) (z:=(-7483)) (w:=1026) p99469x1_2 p99469x2_3
private theorem p99469x0_3 : Sum (page 99469) 0 75 2781 := join (a:=0) (n:=32) (m:=43) (z:=9238) (w:=(-6457)) p99469x0_1 p99469x1_3
private theorem r99469 : Mixed 99469 99470 := rect_one (certify (K:=130) (blocks:=75) (s:=(-440)) (t:=2781) (by decide +kernel) s99469x0_1 p99469x0_3 (by decide +kernel))
private theorem g99469 : Mixed 99470 99487 := from_sparse (skip_interval (n:=17) (w:=0x20281006021a8203e02048103202058400602) (by decide +kernel))
private theorem s99487x0_1 : Sum (candidate 99487) 1 130 (-440) := checked (by decide +kernel)
private theorem p99487x0_1 : Sum (page 99487) 0 32 9228 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99487x1_2 : Sum (page 99487) 32 32 (-7473) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99487x2_3 : Sum (page 99487) 64 11 1026 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99487x1_3 : Sum (page 99487) 32 43 (-6447) := join (a:=32) (n:=32) (m:=11) (z:=(-7473)) (w:=1026) p99487x1_2 p99487x2_3
private theorem p99487x0_3 : Sum (page 99487) 0 75 2781 := join (a:=0) (n:=32) (m:=43) (z:=9228) (w:=(-6447)) p99487x0_1 p99487x1_3
private theorem r99487 : Mixed 99487 99488 := rect_one (certify (K:=130) (blocks:=75) (s:=(-440)) (t:=2781) (by decide +kernel) s99487x0_1 p99487x0_3 (by decide +kernel))
private theorem g99487 : Mixed 99488 99497 := from_sparse (skip_interval (n:=9) (w:=0x80d8084a04038080620) (by decide +kernel))
private theorem s99497x0_1 : Sum (candidate 99497) 1 130 (-427) := checked (by decide +kernel)
private theorem p99497x0_1 : Sum (page 99497) 0 32 9220 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99497x1_2 : Sum (page 99497) 32 32 (-7492) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99497x2_3 : Sum (page 99497) 64 11 1040 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99497x1_3 : Sum (page 99497) 32 43 (-6452) := join (a:=32) (n:=32) (m:=11) (z:=(-7492)) (w:=1040) p99497x1_2 p99497x2_3
private theorem p99497x0_3 : Sum (page 99497) 0 75 2768 := join (a:=0) (n:=32) (m:=43) (z:=9220) (w:=(-6452)) p99497x0_1 p99497x1_3
private theorem r99497 : Mixed 99497 99498 := rect_one (certify (K:=130) (blocks:=75) (s:=(-427)) (t:=2768) (by decide +kernel) s99497x0_1 p99497x0_3 (by decide +kernel))
private theorem g99497 : Mixed 99498 99523 := from_sparse (skip_interval (n:=25) (w:=0x20b9000602058100a02048217e024b8100602028402602018103a02) (by decide +kernel))
private theorem s99523x0_1 : Sum (candidate 99523) 1 130 (-414) := checked (by decide +kernel)
private theorem p99523x0_1 : Sum (page 99523) 0 32 9229 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99523x1_2 : Sum (page 99523) 32 32 (-7506) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99523x2_3 : Sum (page 99523) 64 11 1032 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99523x1_3 : Sum (page 99523) 32 43 (-6474) := join (a:=32) (n:=32) (m:=11) (z:=(-7506)) (w:=1032) p99523x1_2 p99523x2_3
private theorem p99523x0_3 : Sum (page 99523) 0 75 2755 := join (a:=0) (n:=32) (m:=43) (z:=9229) (w:=(-6474)) p99523x0_1 p99523x1_3
private theorem r99523 : Mixed 99523 99524 := rect_one (certify (K:=130) (blocks:=75) (s:=(-414)) (t:=2755) (by decide +kernel) s99523x0_1 p99523x0_3 (by decide +kernel))
private theorem g99523 : Mixed 99524 99527 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s99527x0_1 : Sum (candidate 99527) 1 130 (-419) := checked (by decide +kernel)
private theorem p99527x0_1 : Sum (page 99527) 0 32 9229 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99527x1_2 : Sum (page 99527) 32 32 (-7498) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99527x2_3 : Sum (page 99527) 64 11 1029 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99527x1_3 : Sum (page 99527) 32 43 (-6469) := join (a:=32) (n:=32) (m:=11) (z:=(-7498)) (w:=1029) p99527x1_2 p99527x2_3
private theorem p99527x0_3 : Sum (page 99527) 0 75 2760 := join (a:=0) (n:=32) (m:=43) (z:=9229) (w:=(-6469)) p99527x0_1 p99527x1_3
private theorem r99527 : Mixed 99527 99528 := rect_one (certify (K:=130) (blocks:=75) (s:=(-419)) (t:=2760) (by decide +kernel) s99527x0_1 p99527x0_3 (by decide +kernel))
private theorem g99527 : Mixed 99528 99529 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s99529x0_1 : Sum (candidate 99529) 1 130 (-414) := checked (by decide +kernel)
private theorem p99529x0_1 : Sum (page 99529) 0 32 9230 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99529x1_2 : Sum (page 99529) 32 32 (-7498) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99529x2_3 : Sum (page 99529) 64 11 1023 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99529x1_3 : Sum (page 99529) 32 43 (-6475) := join (a:=32) (n:=32) (m:=11) (z:=(-7498)) (w:=1023) p99529x1_2 p99529x2_3
private theorem p99529x0_3 : Sum (page 99529) 0 75 2755 := join (a:=0) (n:=32) (m:=43) (z:=9230) (w:=(-6475)) p99529x0_1 p99529x1_3
private theorem r99529 : Mixed 99529 99530 := rect_one (certify (K:=130) (blocks:=75) (s:=(-414)) (t:=2755) (by decide +kernel) s99529x0_1 p99529x0_3 (by decide +kernel))
private theorem g99529 : Mixed 99530 99551 := from_sparse (skip_interval (n:=21) (w:=0x2288100e02028200602548101602018400a02038101202) (by decide +kernel))
private theorem s99551x0_1 : Sum (candidate 99551) 1 130 (-425) := checked (by decide +kernel)
private theorem p99551x0_1 : Sum (page 99551) 0 32 9238 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99551x1_2 : Sum (page 99551) 32 32 (-7486) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99551x2_3 : Sum (page 99551) 64 11 1014 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99551x1_3 : Sum (page 99551) 32 43 (-6472) := join (a:=32) (n:=32) (m:=11) (z:=(-7486)) (w:=1014) p99551x1_2 p99551x2_3
private theorem p99551x0_3 : Sum (page 99551) 0 75 2766 := join (a:=0) (n:=32) (m:=43) (z:=9238) (w:=(-6472)) p99551x0_1 p99551x1_3
private theorem r99551 : Mixed 99551 99552 := rect_one (certify (K:=130) (blocks:=75) (s:=(-425)) (t:=2766) (by decide +kernel) s99551x0_1 p99551x0_3 (by decide +kernel))
private theorem g99551 : Mixed 99552 99559 := from_sparse (skip_interval (n:=7) (w:=0x83a0401808e220) (by decide +kernel))
private theorem s99559x0_1 : Sum (candidate 99559) 1 130 (-417) := checked (by decide +kernel)
private theorem p99559x0_1 : Sum (page 99559) 0 32 9249 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99559x1_2 : Sum (page 99559) 32 32 (-7507) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99559x2_3 : Sum (page 99559) 64 11 1016 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99559x1_3 : Sum (page 99559) 32 43 (-6491) := join (a:=32) (n:=32) (m:=11) (z:=(-7507)) (w:=1016) p99559x1_2 p99559x2_3
private theorem p99559x0_3 : Sum (page 99559) 0 75 2758 := join (a:=0) (n:=32) (m:=43) (z:=9249) (w:=(-6491)) p99559x0_1 p99559x1_3
private theorem r99559 : Mixed 99559 99560 := rect_one (certify (K:=130) (blocks:=75) (s:=(-417)) (t:=2758) (by decide +kernel) s99559x0_1 p99559x0_3 (by decide +kernel))
private theorem g99559 : Mixed 99560 99563 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s99563x0_1 : Sum (candidate 99563) 1 130 (-435) := checked (by decide +kernel)
private theorem p99563x0_1 : Sum (page 99563) 0 32 9261 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99563x1_2 : Sum (page 99563) 32 32 (-7498) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99563x2_3 : Sum (page 99563) 64 11 1013 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99563x1_3 : Sum (page 99563) 32 43 (-6485) := join (a:=32) (n:=32) (m:=11) (z:=(-7498)) (w:=1013) p99563x1_2 p99563x2_3
private theorem p99563x0_3 : Sum (page 99563) 0 75 2776 := join (a:=0) (n:=32) (m:=43) (z:=9261) (w:=(-6485)) p99563x0_1 p99563x1_3
private theorem r99563 : Mixed 99563 99564 := rect_one (certify (K:=130) (blocks:=75) (s:=(-435)) (t:=2776) (by decide +kernel) s99563x0_1 p99563x0_3 (by decide +kernel))
private theorem g99563 : Mixed 99564 99571 := from_sparse (skip_interval (n:=7) (w:=0x82210048080a04) (by decide +kernel))
private theorem s99571x0_1 : Sum (candidate 99571) 1 130 (-448) := checked (by decide +kernel)
private theorem p99571x0_1 : Sum (page 99571) 0 32 9284 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99571x1_2 : Sum (page 99571) 32 32 (-7506) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99571x2_3 : Sum (page 99571) 64 11 1011 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99571x1_3 : Sum (page 99571) 32 43 (-6495) := join (a:=32) (n:=32) (m:=11) (z:=(-7506)) (w:=1011) p99571x1_2 p99571x2_3
private theorem p99571x0_3 : Sum (page 99571) 0 75 2789 := join (a:=0) (n:=32) (m:=43) (z:=9284) (w:=(-6495)) p99571x0_1 p99571x1_3
private theorem r99571 : Mixed 99571 99572 := rect_one (certify (K:=130) (blocks:=75) (s:=(-448)) (t:=2789) (by decide +kernel) s99571x0_1 p99571x0_3 (by decide +kernel))
private theorem g99571 : Mixed 99572 99577 := from_sparse (skip_interval (n:=5) (w:=0x80c8080604) (by decide +kernel))
private theorem s99577x0_1 : Sum (candidate 99577) 1 130 (-419) := checked (by decide +kernel)
private theorem p99577x0_1 : Sum (page 99577) 0 32 9273 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99577x1_2 : Sum (page 99577) 32 32 (-7515) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99577x2_3 : Sum (page 99577) 64 11 1002 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99577x1_3 : Sum (page 99577) 32 43 (-6513) := join (a:=32) (n:=32) (m:=11) (z:=(-7515)) (w:=1002) p99577x1_2 p99577x2_3
private theorem p99577x0_3 : Sum (page 99577) 0 75 2760 := join (a:=0) (n:=32) (m:=43) (z:=9273) (w:=(-6513)) p99577x0_1 p99577x1_3
private theorem r99577 : Mixed 99577 99578 := rect_one (certify (K:=130) (blocks:=75) (s:=(-419)) (t:=2760) (by decide +kernel) s99577x0_1 p99577x0_3 (by decide +kernel))
private theorem g99577 : Mixed 99578 99581 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s99581x0_1 : Sum (candidate 99581) 1 130 (-432) := checked (by decide +kernel)
private theorem p99581x0_1 : Sum (page 99581) 0 32 9258 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99581x1_2 : Sum (page 99581) 32 32 (-7484) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99581x2_3 : Sum (page 99581) 64 11 999 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99581x1_3 : Sum (page 99581) 32 43 (-6485) := join (a:=32) (n:=32) (m:=11) (z:=(-7484)) (w:=999) p99581x1_2 p99581x2_3
private theorem p99581x0_3 : Sum (page 99581) 0 75 2773 := join (a:=0) (n:=32) (m:=43) (z:=9258) (w:=(-6485)) p99581x0_1 p99581x1_3
private theorem r99581 : Mixed 99581 99582 := rect_one (certify (K:=130) (blocks:=75) (s:=(-432)) (t:=2773) (by decide +kernel) s99581x0_1 p99581x0_3 (by decide +kernel))
private theorem g99581 : Mixed 99582 99607 := from_sparse (skip_interval (n:=25) (w:=0x2028103602338411202018100a02068200602038106a0204c00f202) (by decide +kernel))
private theorem s99607x0_1 : Sum (candidate 99607) 1 130 (-455) := checked (by decide +kernel)
private theorem p99607x0_1 : Sum (page 99607) 0 32 9284 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99607x1_2 : Sum (page 99607) 32 32 (-7507) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99607x2_3 : Sum (page 99607) 64 11 1019 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99607x1_3 : Sum (page 99607) 32 43 (-6488) := join (a:=32) (n:=32) (m:=11) (z:=(-7507)) (w:=1019) p99607x1_2 p99607x2_3
private theorem p99607x0_3 : Sum (page 99607) 0 75 2796 := join (a:=0) (n:=32) (m:=43) (z:=9284) (w:=(-6488)) p99607x0_1 p99607x1_3
private theorem r99607 : Mixed 99607 99608 := rect_one (certify (K:=130) (blocks:=75) (s:=(-455)) (t:=2796) (by decide +kernel) s99607x0_1 p99607x0_3 (by decide +kernel))
private theorem g99607 : Mixed 99608 99611 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s99611x0_1 : Sum (candidate 99611) 1 130 (-456) := checked (by decide +kernel)
private theorem p99611x0_1 : Sum (page 99611) 0 32 9263 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99611x1_2 : Sum (page 99611) 32 32 (-7481) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99611x2_3 : Sum (page 99611) 64 11 1015 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99611x1_3 : Sum (page 99611) 32 43 (-6466) := join (a:=32) (n:=32) (m:=11) (z:=(-7481)) (w:=1015) p99611x1_2 p99611x2_3
private theorem p99611x0_3 : Sum (page 99611) 0 75 2797 := join (a:=0) (n:=32) (m:=43) (z:=9263) (w:=(-6466)) p99611x0_1 p99611x1_3
private theorem r99611 : Mixed 99611 99612 := rect_one (certify (K:=130) (blocks:=75) (s:=(-456)) (t:=2797) (by decide +kernel) s99611x0_1 p99611x0_3 (by decide +kernel))
private theorem g99611 : Mixed 99612 99623 := from_sparse (skip_interval (n:=11) (w:=0x81204068086220018082e04) (by decide +kernel))
private theorem s99623x0_1 : Sum (candidate 99623) 1 130 (-457) := checked (by decide +kernel)
private theorem p99623x0_1 : Sum (page 99623) 0 32 9272 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99623x1_2 : Sum (page 99623) 32 32 (-7497) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99623x2_3 : Sum (page 99623) 64 11 1023 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99623x1_3 : Sum (page 99623) 32 43 (-6474) := join (a:=32) (n:=32) (m:=11) (z:=(-7497)) (w:=1023) p99623x1_2 p99623x2_3
private theorem p99623x0_3 : Sum (page 99623) 0 75 2798 := join (a:=0) (n:=32) (m:=43) (z:=9272) (w:=(-6474)) p99623x0_1 p99623x1_3
private theorem r99623 : Mixed 99623 99624 := rect_one (certify (K:=130) (blocks:=75) (s:=(-457)) (t:=2798) (by decide +kernel) s99623x0_1 p99623x0_3 (by decide +kernel))
private theorem g99623 : Mixed 99624 99643 := from_sparse (skip_interval (n:=19) (w:=0x84a0804808220402808061003808860401808fa08) (by decide +kernel))
private theorem s99643x0_1 : Sum (candidate 99643) 1 130 (-463) := checked (by decide +kernel)
private theorem p99643x0_1 : Sum (page 99643) 0 32 9234 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99643x1_2 : Sum (page 99643) 32 32 (-7446) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99643x2_3 : Sum (page 99643) 64 11 1016 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99643x1_3 : Sum (page 99643) 32 43 (-6430) := join (a:=32) (n:=32) (m:=11) (z:=(-7446)) (w:=1016) p99643x1_2 p99643x2_3
private theorem p99643x0_3 : Sum (page 99643) 0 75 2804 := join (a:=0) (n:=32) (m:=43) (z:=9234) (w:=(-6430)) p99643x0_1 p99643x1_3
private theorem r99643 : Mixed 99643 99644 := rect_one (certify (K:=130) (blocks:=75) (s:=(-463)) (t:=2804) (by decide +kernel) s99643x0_1 p99643x0_3 (by decide +kernel))
private theorem g99643 : Mixed 99644 99661 := from_sparse (skip_interval (n:=17) (w:=0x403808360802809c6040180816407d8080604) (by decide +kernel))
private theorem s99661x0_1 : Sum (candidate 99661) 1 130 (-456) := checked (by decide +kernel)
private theorem p99661x0_1 : Sum (page 99661) 0 32 9207 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99661x1_2 : Sum (page 99661) 32 32 (-7427) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99661x2_3 : Sum (page 99661) 64 11 1017 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99661x1_3 : Sum (page 99661) 32 43 (-6410) := join (a:=32) (n:=32) (m:=11) (z:=(-7427)) (w:=1017) p99661x1_2 p99661x2_3
private theorem p99661x0_3 : Sum (page 99661) 0 75 2797 := join (a:=0) (n:=32) (m:=43) (z:=9207) (w:=(-6410)) p99661x0_1 p99661x1_3
private theorem r99661 : Mixed 99661 99662 := rect_one (certify (K:=130) (blocks:=75) (s:=(-456)) (t:=2797) (by decide +kernel) s99661x0_1 p99661x0_3 (by decide +kernel))
private theorem g99661 : Mixed 99662 99667 := from_sparse (skip_interval (n:=5) (w:=0x2028400602) (by decide +kernel))
private theorem s99667x0_1 : Sum (candidate 99667) 1 130 (-473) := checked (by decide +kernel)
private theorem p99667x0_1 : Sum (page 99667) 0 32 9181 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99667x1_2 : Sum (page 99667) 32 32 (-7386) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99667x2_3 : Sum (page 99667) 64 11 1019 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99667x1_3 : Sum (page 99667) 32 43 (-6367) := join (a:=32) (n:=32) (m:=11) (z:=(-7386)) (w:=1019) p99667x1_2 p99667x2_3
private theorem p99667x0_3 : Sum (page 99667) 0 75 2814 := join (a:=0) (n:=32) (m:=43) (z:=9181) (w:=(-6367)) p99667x0_1 p99667x1_3
private theorem r99667 : Mixed 99667 99668 := rect_one (certify (K:=130) (blocks:=75) (s:=(-473)) (t:=2814) (by decide +kernel) s99667x0_1 p99667x0_3 (by decide +kernel))
private theorem g99667 : Mixed 99668 99679 := from_sparse (skip_interval (n:=11) (w:=0xa0e04048080e08058080604) (by decide +kernel))
private theorem s99679x0_1 : Sum (candidate 99679) 1 130 (-456) := checked (by decide +kernel)
private theorem p99679x0_1 : Sum (page 99679) 0 32 9190 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99679x1_2 : Sum (page 99679) 32 32 (-7418) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99679x2_3 : Sum (page 99679) 64 11 1025 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99679x1_3 : Sum (page 99679) 32 43 (-6393) := join (a:=32) (n:=32) (m:=11) (z:=(-7418)) (w:=1025) p99679x1_2 p99679x2_3
private theorem p99679x0_3 : Sum (page 99679) 0 75 2797 := join (a:=0) (n:=32) (m:=43) (z:=9190) (w:=(-6393)) p99679x0_1 p99679x1_3
private theorem r99679 : Mixed 99679 99680 := rect_one (certify (K:=130) (blocks:=75) (s:=(-456)) (t:=2797) (by decide +kernel) s99679x0_1 p99679x0_3 (by decide +kernel))
private theorem g99679 : Mixed 99680 99689 := from_sparse (skip_interval (n:=9) (w:=0x8018080a04298080620) (by decide +kernel))
private theorem s99689x0_1 : Sum (candidate 99689) 1 130 (-460) := checked (by decide +kernel)
private theorem p99689x0_1 : Sum (page 99689) 0 32 9189 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99689x1_2 : Sum (page 99689) 32 32 (-7400) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99689x2_3 : Sum (page 99689) 64 11 1012 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99689x1_3 : Sum (page 99689) 32 43 (-6388) := join (a:=32) (n:=32) (m:=11) (z:=(-7400)) (w:=1012) p99689x1_2 p99689x2_3
private theorem p99689x0_3 : Sum (page 99689) 0 75 2801 := join (a:=0) (n:=32) (m:=43) (z:=9189) (w:=(-6388)) p99689x0_1 p99689x1_3
private theorem r99689 : Mixed 99689 99690 := rect_one (certify (K:=130) (blocks:=75) (s:=(-460)) (t:=2801) (by decide +kernel) s99689x0_1 p99689x0_3 (by decide +kernel))
private theorem g99689 : Mixed 99690 99707 := from_sparse (skip_interval (n:=17) (w:=0x2018216602038100602068400a02048110602) (by decide +kernel))
private theorem s99707x0_1 : Sum (candidate 99707) 1 130 (-473) := checked (by decide +kernel)
private theorem p99707x0_1 : Sum (page 99707) 0 32 9198 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99707x1_2 : Sum (page 99707) 32 32 (-7399) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99707x2_3 : Sum (page 99707) 64 11 1015 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99707x1_3 : Sum (page 99707) 32 43 (-6384) := join (a:=32) (n:=32) (m:=11) (z:=(-7399)) (w:=1015) p99707x1_2 p99707x2_3
private theorem p99707x0_3 : Sum (page 99707) 0 75 2814 := join (a:=0) (n:=32) (m:=43) (z:=9198) (w:=(-6384)) p99707x0_1 p99707x1_3
private theorem r99707 : Mixed 99707 99708 := rect_one (certify (K:=130) (blocks:=75) (s:=(-473)) (t:=2814) (by decide +kernel) s99707x0_1 p99707x0_3 (by decide +kernel))
private theorem g99707 : Mixed 99708 99709 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s99709x0_1 : Sum (candidate 99709) 1 130 (-473) := checked (by decide +kernel)
private theorem p99709x0_1 : Sum (page 99709) 0 32 9207 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99709x1_2 : Sum (page 99709) 32 32 (-7405) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99709x2_3 : Sum (page 99709) 64 11 1012 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99709x1_3 : Sum (page 99709) 32 43 (-6393) := join (a:=32) (n:=32) (m:=11) (z:=(-7405)) (w:=1012) p99709x1_2 p99709x2_3
private theorem p99709x0_3 : Sum (page 99709) 0 75 2814 := join (a:=0) (n:=32) (m:=43) (z:=9207) (w:=(-6393)) p99709x0_1 p99709x1_3
private theorem r99709 : Mixed 99709 99710 := rect_one (certify (K:=130) (blocks:=75) (s:=(-473)) (t:=2814) (by decide +kernel) s99709x0_1 p99709x0_3 (by decide +kernel))
private theorem g99709 : Mixed 99710 99713 := from_sparse (skip_interval (n:=3) (w:=0x200a202) (by decide +kernel))
private theorem s99713x0_1 : Sum (candidate 99713) 1 130 (-476) := checked (by decide +kernel)
private theorem p99713x0_1 : Sum (page 99713) 0 32 9190 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99713x1_2 : Sum (page 99713) 32 32 (-7394) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99713x2_3 : Sum (page 99713) 64 11 1021 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99713x1_3 : Sum (page 99713) 32 43 (-6373) := join (a:=32) (n:=32) (m:=11) (z:=(-7394)) (w:=1021) p99713x1_2 p99713x2_3
private theorem p99713x0_3 : Sum (page 99713) 0 75 2817 := join (a:=0) (n:=32) (m:=43) (z:=9190) (w:=(-6373)) p99713x0_1 p99713x1_3
private theorem r99713 : Mixed 99713 99714 := rect_one (certify (K:=130) (blocks:=75) (s:=(-476)) (t:=2817) (by decide +kernel) s99713x0_1 p99713x0_3 (by decide +kernel))
private theorem g99713 : Mixed 99714 99719 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s99719x0_1 : Sum (candidate 99719) 1 130 (-485) := checked (by decide +kernel)
private theorem p99719x0_1 : Sum (page 99719) 0 32 9201 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99719x1_2 : Sum (page 99719) 32 32 (-7403) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99719x2_3 : Sum (page 99719) 64 11 1028 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99719x1_3 : Sum (page 99719) 32 43 (-6375) := join (a:=32) (n:=32) (m:=11) (z:=(-7403)) (w:=1028) p99719x1_2 p99719x2_3
private theorem p99719x0_3 : Sum (page 99719) 0 75 2826 := join (a:=0) (n:=32) (m:=43) (z:=9201) (w:=(-6375)) p99719x0_1 p99719x1_3
private theorem r99719 : Mixed 99719 99720 := rect_one (certify (K:=130) (blocks:=75) (s:=(-485)) (t:=2826) (by decide +kernel) s99719x0_1 p99719x0_3 (by decide +kernel))
private theorem g99719 : Mixed 99720 99721 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s99721x0_1 : Sum (candidate 99721) 1 130 (-475) := checked (by decide +kernel)
private theorem p99721x0_1 : Sum (page 99721) 0 32 9200 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99721x1_2 : Sum (page 99721) 32 32 (-7413) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99721x2_3 : Sum (page 99721) 64 11 1029 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99721x1_3 : Sum (page 99721) 32 43 (-6384) := join (a:=32) (n:=32) (m:=11) (z:=(-7413)) (w:=1029) p99721x1_2 p99721x2_3
private theorem p99721x0_3 : Sum (page 99721) 0 75 2816 := join (a:=0) (n:=32) (m:=43) (z:=9200) (w:=(-6384)) p99721x0_1 p99721x1_3
private theorem r99721 : Mixed 99721 99722 := rect_one (certify (K:=130) (blocks:=75) (s:=(-475)) (t:=2816) (by decide +kernel) s99721x0_1 p99721x0_3 (by decide +kernel))
private theorem g99721 : Mixed 99722 99733 := from_sparse (skip_interval (n:=11) (w:=0x102602048403e020c8100602) (by decide +kernel))
private theorem s99733x0_1 : Sum (candidate 99733) 1 130 (-473) := checked (by decide +kernel)
private theorem p99733x0_1 : Sum (page 99733) 0 32 9201 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99733x1_2 : Sum (page 99733) 32 32 (-7415) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99733x2_3 : Sum (page 99733) 64 11 1028 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99733x1_3 : Sum (page 99733) 32 43 (-6387) := join (a:=32) (n:=32) (m:=11) (z:=(-7415)) (w:=1028) p99733x1_2 p99733x2_3
private theorem p99733x0_3 : Sum (page 99733) 0 75 2814 := join (a:=0) (n:=32) (m:=43) (z:=9201) (w:=(-6387)) p99733x0_1 p99733x1_3
private theorem r99733 : Mixed 99733 99734 := rect_one (certify (K:=130) (blocks:=75) (s:=(-473)) (t:=2814) (by decide +kernel) s99733x0_1 p99733x0_3 (by decide +kernel))
private theorem g99733 : Mixed 99734 99761 := from_sparse (skip_interval (n:=27) (w:=0x400602038100a02018202e02068101202028800e02018102202058200602) (by decide +kernel))
private theorem s99761x0_1 : Sum (candidate 99761) 1 130 (-478) := checked (by decide +kernel)
private theorem p99761x0_1 : Sum (page 99761) 0 32 9255 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99761x1_2 : Sum (page 99761) 32 32 (-7461) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99761x2_3 : Sum (page 99761) 64 11 1025 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99761x1_3 : Sum (page 99761) 32 43 (-6436) := join (a:=32) (n:=32) (m:=11) (z:=(-7461)) (w:=1025) p99761x1_2 p99761x2_3
private theorem p99761x0_3 : Sum (page 99761) 0 75 2819 := join (a:=0) (n:=32) (m:=43) (z:=9255) (w:=(-6436)) p99761x0_1 p99761x1_3
private theorem r99761 : Mixed 99761 99762 := rect_one (certify (K:=130) (blocks:=75) (s:=(-478)) (t:=2819) (by decide +kernel) s99761x0_1 p99761x0_3 (by decide +kernel))
private theorem g99761 : Mixed 99762 99767 := from_sparse (skip_interval (n:=5) (w:=0x20d8108602) (by decide +kernel))
private theorem s99767x0_1 : Sum (candidate 99767) 1 130 (-492) := checked (by decide +kernel)
private theorem p99767x0_1 : Sum (page 99767) 0 32 9259 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99767x1_2 : Sum (page 99767) 32 32 (-7449) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99767x2_3 : Sum (page 99767) 64 11 1023 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99767x1_3 : Sum (page 99767) 32 43 (-6426) := join (a:=32) (n:=32) (m:=11) (z:=(-7449)) (w:=1023) p99767x1_2 p99767x2_3
private theorem p99767x0_3 : Sum (page 99767) 0 75 2833 := join (a:=0) (n:=32) (m:=43) (z:=9259) (w:=(-6426)) p99767x0_1 p99767x1_3
private theorem r99767 : Mixed 99767 99768 := rect_one (certify (K:=130) (blocks:=75) (s:=(-492)) (t:=2833) (by decide +kernel) s99767x0_1 p99767x0_3 (by decide +kernel))
private theorem g99767 : Mixed 99768 99787 := from_sparse (skip_interval (n:=19) (w:=0x80a080480816043880806400c8082204018082608) (by decide +kernel))
private theorem s99787x0_1 : Sum (candidate 99787) 1 130 (-496) := checked (by decide +kernel)
private theorem p99787x0_1 : Sum (page 99787) 0 32 9233 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99787x1_2 : Sum (page 99787) 32 32 (-7404) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99787x2_3 : Sum (page 99787) 64 11 1008 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99787x1_3 : Sum (page 99787) 32 43 (-6396) := join (a:=32) (n:=32) (m:=11) (z:=(-7404)) (w:=1008) p99787x1_2 p99787x2_3
private theorem p99787x0_3 : Sum (page 99787) 0 75 2837 := join (a:=0) (n:=32) (m:=43) (z:=9233) (w:=(-6396)) p99787x0_1 p99787x1_3
private theorem r99787 : Mixed 99787 99788 := rect_one (certify (K:=130) (blocks:=75) (s:=(-496)) (t:=2837) (by decide +kernel) s99787x0_1 p99787x0_3 (by decide +kernel))
private theorem g99787 : Mixed 99788 99793 := from_sparse (skip_interval (n:=5) (w:=0x10248080604) (by decide +kernel))
private theorem s99793x0_1 : Sum (candidate 99793) 1 130 (-499) := checked (by decide +kernel)
private theorem p99793x0_1 : Sum (page 99793) 0 32 9232 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99793x1_2 : Sum (page 99793) 32 32 (-7413) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99793x2_3 : Sum (page 99793) 64 11 1021 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99793x1_3 : Sum (page 99793) 32 43 (-6392) := join (a:=32) (n:=32) (m:=11) (z:=(-7413)) (w:=1021) p99793x1_2 p99793x2_3
private theorem p99793x0_3 : Sum (page 99793) 0 75 2840 := join (a:=0) (n:=32) (m:=43) (z:=9232) (w:=(-6392)) p99793x0_1 p99793x1_3
private theorem r99793 : Mixed 99793 99794 := rect_one (certify (K:=130) (blocks:=75) (s:=(-499)) (t:=2840) (by decide +kernel) s99793x0_1 p99793x0_3 (by decide +kernel))
private theorem g99793 : Mixed 99794 99809 := from_sparse (skip_interval (n:=15) (w:=0x800602028101602048200e020b8100602) (by decide +kernel))
private theorem s99809x0_1 : Sum (candidate 99809) 1 130 (-494) := checked (by decide +kernel)
private theorem p99809x0_1 : Sum (page 99809) 0 32 9215 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99809x1_2 : Sum (page 99809) 32 32 (-7403) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99809x2_3 : Sum (page 99809) 64 11 1023 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99809x1_3 : Sum (page 99809) 32 43 (-6380) := join (a:=32) (n:=32) (m:=11) (z:=(-7403)) (w:=1023) p99809x1_2 p99809x2_3
private theorem p99809x0_3 : Sum (page 99809) 0 75 2835 := join (a:=0) (n:=32) (m:=43) (z:=9215) (w:=(-6380)) p99809x0_1 p99809x1_3
private theorem r99809 : Mixed 99809 99810 := rect_one (certify (K:=130) (blocks:=75) (s:=(-494)) (t:=2835) (by decide +kernel) s99809x0_1 p99809x0_3 (by decide +kernel))
private theorem g99809 : Mixed 99810 99817 := from_sparse (skip_interval (n:=7) (w:=0x200a02018112e02) (by decide +kernel))
private theorem s99817x0_1 : Sum (candidate 99817) 1 130 (-504) := checked (by decide +kernel)
private theorem p99817x0_1 : Sum (page 99817) 0 32 9220 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99817x1_2 : Sum (page 99817) 32 32 (-7386) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99817x2_3 : Sum (page 99817) 64 11 1011 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99817x1_3 : Sum (page 99817) 32 43 (-6375) := join (a:=32) (n:=32) (m:=11) (z:=(-7386)) (w:=1011) p99817x1_2 p99817x2_3
private theorem p99817x0_3 : Sum (page 99817) 0 75 2845 := join (a:=0) (n:=32) (m:=43) (z:=9220) (w:=(-6375)) p99817x0_1 p99817x1_3
private theorem r99817 : Mixed 99817 99818 := rect_one (certify (K:=130) (blocks:=75) (s:=(-504)) (t:=2845) (by decide +kernel) s99817x0_1 p99817x0_3 (by decide +kernel))
private theorem g99817 : Mixed 99818 99823 := from_sparse (skip_interval (n:=5) (w:=0x2568103602) (by decide +kernel))
private theorem s99823x0_1 : Sum (candidate 99823) 1 130 (-456) := checked (by decide +kernel)
private theorem p99823x0_1 : Sum (page 99823) 0 32 9191 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99823x1_2 : Sum (page 99823) 32 32 (-7401) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99823x2_3 : Sum (page 99823) 64 11 1007 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99823x1_3 : Sum (page 99823) 32 43 (-6394) := join (a:=32) (n:=32) (m:=11) (z:=(-7401)) (w:=1007) p99823x1_2 p99823x2_3
private theorem p99823x0_3 : Sum (page 99823) 0 75 2797 := join (a:=0) (n:=32) (m:=43) (z:=9191) (w:=(-6394)) p99823x0_1 p99823x1_3
private theorem r99823 : Mixed 99823 99824 := rect_one (certify (K:=130) (blocks:=75) (s:=(-456)) (t:=2797) (by decide +kernel) s99823x0_1 p99823x0_3 (by decide +kernel))
private theorem g99823 : Mixed 99824 99829 := from_sparse (skip_interval (n:=5) (w:=0x4038080610) (by decide +kernel))
private theorem s99829x0_1 : Sum (candidate 99829) 1 130 (-468) := checked (by decide +kernel)
private theorem p99829x0_1 : Sum (page 99829) 0 32 9185 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99829x1_2 : Sum (page 99829) 32 32 (-7389) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99829x2_3 : Sum (page 99829) 64 11 1013 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99829x1_3 : Sum (page 99829) 32 43 (-6376) := join (a:=32) (n:=32) (m:=11) (z:=(-7389)) (w:=1013) p99829x1_2 p99829x2_3
private theorem p99829x0_3 : Sum (page 99829) 0 75 2809 := join (a:=0) (n:=32) (m:=43) (z:=9185) (w:=(-6376)) p99829x0_1 p99829x1_3
private theorem r99829 : Mixed 99829 99830 := rect_one (certify (K:=130) (blocks:=75) (s:=(-468)) (t:=2809) (by decide +kernel) s99829x0_1 p99829x0_3 (by decide +kernel))
private theorem g99829 : Mixed 99830 99833 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s99833x0_1 : Sum (candidate 99833) 1 130 (-471) := checked (by decide +kernel)
private theorem p99833x0_1 : Sum (page 99833) 0 32 9198 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99833x1_2 : Sum (page 99833) 32 32 (-7395) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99833x2_3 : Sum (page 99833) 64 11 1009 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99833x1_3 : Sum (page 99833) 32 43 (-6386) := join (a:=32) (n:=32) (m:=11) (z:=(-7395)) (w:=1009) p99833x1_2 p99833x2_3
private theorem p99833x0_3 : Sum (page 99833) 0 75 2812 := join (a:=0) (n:=32) (m:=43) (z:=9198) (w:=(-6386)) p99833x0_1 p99833x1_3
private theorem r99833 : Mixed 99833 99834 := rect_one (certify (K:=130) (blocks:=75) (s:=(-471)) (t:=2812) (by decide +kernel) s99833x0_1 p99833x0_3 (by decide +kernel))
private theorem g99833 : Mixed 99834 99839 := from_sparse (skip_interval (n:=5) (w:=0x2048100a02) (by decide +kernel))
private theorem s99839x0_1 : Sum (candidate 99839) 1 130 (-483) := checked (by decide +kernel)
private theorem p99839x0_1 : Sum (page 99839) 0 32 9225 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99839x1_2 : Sum (page 99839) 32 32 (-7406) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99839x2_3 : Sum (page 99839) 64 11 1005 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99839x1_3 : Sum (page 99839) 32 43 (-6401) := join (a:=32) (n:=32) (m:=11) (z:=(-7406)) (w:=1005) p99839x1_2 p99839x2_3
private theorem p99839x0_3 : Sum (page 99839) 0 75 2824 := join (a:=0) (n:=32) (m:=43) (z:=9225) (w:=(-6401)) p99839x0_1 p99839x1_3
private theorem r99839 : Mixed 99839 99840 := rect_one (certify (K:=130) (blocks:=75) (s:=(-483)) (t:=2824) (by decide +kernel) s99839x0_1 p99839x0_3 (by decide +kernel))
private theorem g99839 : Mixed 99840 99859 := from_sparse (skip_interval (n:=19) (w:=0x87a10048081a040f8080608058080a04018080ec3) (by decide +kernel))
private theorem s99859x0_1 : Sum (candidate 99859) 1 130 (-445) := checked (by decide +kernel)
private theorem p99859x0_1 : Sum (page 99859) 0 32 9204 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99859x1_2 : Sum (page 99859) 32 32 (-7405) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99859x2_3 : Sum (page 99859) 64 11 987 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99859x1_3 : Sum (page 99859) 32 43 (-6418) := join (a:=32) (n:=32) (m:=11) (z:=(-7405)) (w:=987) p99859x1_2 p99859x2_3
private theorem p99859x0_3 : Sum (page 99859) 0 75 2786 := join (a:=0) (n:=32) (m:=43) (z:=9204) (w:=(-6418)) p99859x0_1 p99859x1_3
private theorem r99859 : Mixed 99859 99860 := rect_one (certify (K:=130) (blocks:=75) (s:=(-445)) (t:=2786) (by decide +kernel) s99859x0_1 p99859x0_3 (by decide +kernel))
private theorem g99859 : Mixed 99860 99871 := from_sparse (skip_interval (n:=11) (w:=0x80e04018080a08128080604) (by decide +kernel))
private theorem s99871x0_1 : Sum (candidate 99871) 1 130 (-406) := checked (by decide +kernel)
private theorem p99871x0_1 : Sum (page 99871) 0 32 9202 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99871x1_2 : Sum (page 99871) 32 32 (-7441) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99871x2_3 : Sum (page 99871) 64 11 986 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99871x1_3 : Sum (page 99871) 32 43 (-6455) := join (a:=32) (n:=32) (m:=11) (z:=(-7441)) (w:=986) p99871x1_2 p99871x2_3
private theorem p99871x0_3 : Sum (page 99871) 0 75 2747 := join (a:=0) (n:=32) (m:=43) (z:=9202) (w:=(-6455)) p99871x0_1 p99871x1_3
private theorem r99871 : Mixed 99871 99872 := rect_one (certify (K:=130) (blocks:=75) (s:=(-406)) (t:=2747) (by decide +kernel) s99871x0_1 p99871x0_3 (by decide +kernel))
private theorem g99871 : Mixed 99872 99877 := from_sparse (skip_interval (n:=5) (w:=0x43e8091220) (by decide +kernel))
private theorem s99877x0_1 : Sum (candidate 99877) 1 130 (-393) := checked (by decide +kernel)
private theorem p99877x0_1 : Sum (page 99877) 0 32 9193 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99877x1_2 : Sum (page 99877) 32 32 (-7440) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99877x2_3 : Sum (page 99877) 64 11 981 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99877x1_3 : Sum (page 99877) 32 43 (-6459) := join (a:=32) (n:=32) (m:=11) (z:=(-7440)) (w:=981) p99877x1_2 p99877x2_3
private theorem p99877x0_3 : Sum (page 99877) 0 75 2734 := join (a:=0) (n:=32) (m:=43) (z:=9193) (w:=(-6459)) p99877x0_1 p99877x1_3
private theorem r99877 : Mixed 99877 99878 := rect_one (certify (K:=130) (blocks:=75) (s:=(-393)) (t:=2734) (by decide +kernel) s99877x0_1 p99877x0_3 (by decide +kernel))
private theorem g99877 : Mixed 99878 99881 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s99881x0_1 : Sum (candidate 99881) 1 130 (-385) := checked (by decide +kernel)
private theorem p99881x0_1 : Sum (page 99881) 0 32 9198 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99881x1_2 : Sum (page 99881) 32 32 (-7447) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99881x2_3 : Sum (page 99881) 64 11 975 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99881x1_3 : Sum (page 99881) 32 43 (-6472) := join (a:=32) (n:=32) (m:=11) (z:=(-7447)) (w:=975) p99881x1_2 p99881x2_3
private theorem p99881x0_3 : Sum (page 99881) 0 75 2726 := join (a:=0) (n:=32) (m:=43) (z:=9198) (w:=(-6472)) p99881x0_1 p99881x1_3
private theorem r99881 : Mixed 99881 99882 := rect_one (certify (K:=130) (blocks:=75) (s:=(-385)) (t:=2726) (by decide +kernel) s99881x0_1 p99881x0_3 (by decide +kernel))
private theorem g99881 : Mixed 99882 99901 := from_sparse (skip_interval (n:=19) (w:=0x123602018200a025f81012020b8407602018100e02) (by decide +kernel))
private theorem s99901x0_1 : Sum (candidate 99901) 1 130 (-390) := checked (by decide +kernel)
private theorem p99901x0_1 : Sum (page 99901) 0 32 9216 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99901x1_2 : Sum (page 99901) 32 32 (-7467) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99901x2_3 : Sum (page 99901) 64 11 982 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99901x1_3 : Sum (page 99901) 32 43 (-6485) := join (a:=32) (n:=32) (m:=11) (z:=(-7467)) (w:=982) p99901x1_2 p99901x2_3
private theorem p99901x0_3 : Sum (page 99901) 0 75 2731 := join (a:=0) (n:=32) (m:=43) (z:=9216) (w:=(-6485)) p99901x0_1 p99901x1_3
private theorem r99901 : Mixed 99901 99902 := rect_one (certify (K:=130) (blocks:=75) (s:=(-390)) (t:=2731) (by decide +kernel) s99901x0_1 p99901x0_3 (by decide +kernel))
private theorem g99901 : Mixed 99902 99907 := from_sparse (skip_interval (n:=5) (w:=0x2029000602) (by decide +kernel))
private theorem s99907x0_1 : Sum (candidate 99907) 1 130 (-392) := checked (by decide +kernel)
private theorem p99907x0_1 : Sum (page 99907) 0 32 9219 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99907x1_2 : Sum (page 99907) 32 32 (-7468) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99907x2_3 : Sum (page 99907) 64 11 982 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99907x1_3 : Sum (page 99907) 32 43 (-6486) := join (a:=32) (n:=32) (m:=11) (z:=(-7468)) (w:=982) p99907x1_2 p99907x2_3
private theorem p99907x0_3 : Sum (page 99907) 0 75 2733 := join (a:=0) (n:=32) (m:=43) (z:=9219) (w:=(-6486)) p99907x0_1 p99907x1_3
private theorem r99907 : Mixed 99907 99908 := rect_one (certify (K:=130) (blocks:=75) (s:=(-392)) (t:=2733) (by decide +kernel) s99907x0_1 p99907x0_3 (by decide +kernel))
private theorem g99907 : Mixed 99908 99923 := from_sparse (skip_interval (n:=15) (w:=0x80610518085204018081608188081204) (by decide +kernel))
private theorem s99923x0_1 : Sum (candidate 99923) 1 130 (-416) := checked (by decide +kernel)
private theorem p99923x0_1 : Sum (page 99923) 0 32 9210 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99923x1_2 : Sum (page 99923) 32 32 (-7435) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99923x2_3 : Sum (page 99923) 64 11 982 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99923x1_3 : Sum (page 99923) 32 43 (-6453) := join (a:=32) (n:=32) (m:=11) (z:=(-7435)) (w:=982) p99923x1_2 p99923x2_3
private theorem p99923x0_3 : Sum (page 99923) 0 75 2757 := join (a:=0) (n:=32) (m:=43) (z:=9210) (w:=(-6453)) p99923x0_1 p99923x1_3
private theorem r99923 : Mixed 99923 99924 := rect_one (certify (K:=130) (blocks:=75) (s:=(-416)) (t:=2757) (by decide +kernel) s99923x0_1 p99923x0_3 (by decide +kernel))
private theorem g99923 : Mixed 99924 99929 := from_sparse (skip_interval (n:=5) (w:=0x80d8083204) (by decide +kernel))
private theorem s99929x0_1 : Sum (candidate 99929) 1 130 (-413) := checked (by decide +kernel)
private theorem p99929x0_1 : Sum (page 99929) 0 32 9221 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99929x1_2 : Sum (page 99929) 32 32 (-7454) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99929x2_3 : Sum (page 99929) 64 11 987 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p99929x1_3 : Sum (page 99929) 32 43 (-6467) := join (a:=32) (n:=32) (m:=11) (z:=(-7454)) (w:=987) p99929x1_2 p99929x2_3
private theorem p99929x0_3 : Sum (page 99929) 0 75 2754 := join (a:=0) (n:=32) (m:=43) (z:=9221) (w:=(-6467)) p99929x0_1 p99929x1_3
private theorem r99929 : Mixed 99929 99930 := rect_one (certify (K:=130) (blocks:=75) (s:=(-413)) (t:=2754) (by decide +kernel) s99929x0_1 p99929x0_3 (by decide +kernel))
private theorem g99929 : Mixed 99930 99961 := from_sparse (skip_interval (n:=31) (w:=0x202602018100a020384006023f810b202048202202458100602248800a02018101a02) (by decide +kernel))
private theorem h0_1 : Mixed 99401 99402 := r99401
private theorem h1_2 : Mixed 99402 99409 := g99401
private theorem h2_3 : Mixed 99409 99410 := r99409
private theorem h1_3 : Mixed 99402 99410 := mixed_join (b:=99409) h1_2 h2_3
private theorem h0_3 : Mixed 99401 99410 := mixed_join (b:=99402) h0_1 h1_3
private theorem h3_4 : Mixed 99410 99431 := g99409
private theorem h4_5 : Mixed 99431 99432 := r99431
private theorem h5_6 : Mixed 99432 99439 := g99431
private theorem h4_6 : Mixed 99431 99439 := mixed_join (b:=99432) h4_5 h5_6
private theorem h3_6 : Mixed 99410 99439 := mixed_join (b:=99431) h3_4 h4_6
private theorem h0_6 : Mixed 99401 99439 := mixed_join (b:=99410) h0_3 h3_6
private theorem h6_7 : Mixed 99439 99440 := r99439
private theorem h7_8 : Mixed 99440 99469 := g99439
private theorem h8_9 : Mixed 99469 99470 := r99469
private theorem h7_9 : Mixed 99440 99470 := mixed_join (b:=99469) h7_8 h8_9
private theorem h6_9 : Mixed 99439 99470 := mixed_join (b:=99440) h6_7 h7_9
private theorem h9_10 : Mixed 99470 99487 := g99469
private theorem h10_11 : Mixed 99487 99488 := r99487
private theorem h11_12 : Mixed 99488 99497 := g99487
private theorem h10_12 : Mixed 99487 99497 := mixed_join (b:=99488) h10_11 h11_12
private theorem h9_12 : Mixed 99470 99497 := mixed_join (b:=99487) h9_10 h10_12
private theorem h6_12 : Mixed 99439 99497 := mixed_join (b:=99470) h6_9 h9_12
private theorem h0_12 : Mixed 99401 99497 := mixed_join (b:=99439) h0_6 h6_12
private theorem h12_13 : Mixed 99497 99498 := r99497
private theorem h13_14 : Mixed 99498 99523 := g99497
private theorem h14_15 : Mixed 99523 99524 := r99523
private theorem h13_15 : Mixed 99498 99524 := mixed_join (b:=99523) h13_14 h14_15
private theorem h12_15 : Mixed 99497 99524 := mixed_join (b:=99498) h12_13 h13_15
private theorem h15_16 : Mixed 99524 99527 := g99523
private theorem h16_17 : Mixed 99527 99528 := r99527
private theorem h17_18 : Mixed 99528 99529 := g99527
private theorem h16_18 : Mixed 99527 99529 := mixed_join (b:=99528) h16_17 h17_18
private theorem h15_18 : Mixed 99524 99529 := mixed_join (b:=99527) h15_16 h16_18
private theorem h12_18 : Mixed 99497 99529 := mixed_join (b:=99524) h12_15 h15_18
private theorem h18_19 : Mixed 99529 99530 := r99529
private theorem h19_20 : Mixed 99530 99551 := g99529
private theorem h20_21 : Mixed 99551 99552 := r99551
private theorem h19_21 : Mixed 99530 99552 := mixed_join (b:=99551) h19_20 h20_21
private theorem h18_21 : Mixed 99529 99552 := mixed_join (b:=99530) h18_19 h19_21
private theorem h21_22 : Mixed 99552 99559 := g99551
private theorem h22_23 : Mixed 99559 99560 := r99559
private theorem h23_24 : Mixed 99560 99563 := g99559
private theorem h22_24 : Mixed 99559 99563 := mixed_join (b:=99560) h22_23 h23_24
private theorem h21_24 : Mixed 99552 99563 := mixed_join (b:=99559) h21_22 h22_24
private theorem h18_24 : Mixed 99529 99563 := mixed_join (b:=99552) h18_21 h21_24
private theorem h12_24 : Mixed 99497 99563 := mixed_join (b:=99529) h12_18 h18_24
private theorem h0_24 : Mixed 99401 99563 := mixed_join (b:=99497) h0_12 h12_24
private theorem h24_25 : Mixed 99563 99564 := r99563
private theorem h25_26 : Mixed 99564 99571 := g99563
private theorem h26_27 : Mixed 99571 99572 := r99571
private theorem h25_27 : Mixed 99564 99572 := mixed_join (b:=99571) h25_26 h26_27
private theorem h24_27 : Mixed 99563 99572 := mixed_join (b:=99564) h24_25 h25_27
private theorem h27_28 : Mixed 99572 99577 := g99571
private theorem h28_29 : Mixed 99577 99578 := r99577
private theorem h29_30 : Mixed 99578 99581 := g99577
private theorem h28_30 : Mixed 99577 99581 := mixed_join (b:=99578) h28_29 h29_30
private theorem h27_30 : Mixed 99572 99581 := mixed_join (b:=99577) h27_28 h28_30
private theorem h24_30 : Mixed 99563 99581 := mixed_join (b:=99572) h24_27 h27_30
private theorem h30_31 : Mixed 99581 99582 := r99581
private theorem h31_32 : Mixed 99582 99607 := g99581
private theorem h32_33 : Mixed 99607 99608 := r99607
private theorem h31_33 : Mixed 99582 99608 := mixed_join (b:=99607) h31_32 h32_33
private theorem h30_33 : Mixed 99581 99608 := mixed_join (b:=99582) h30_31 h31_33
private theorem h33_34 : Mixed 99608 99611 := g99607
private theorem h34_35 : Mixed 99611 99612 := r99611
private theorem h35_36 : Mixed 99612 99623 := g99611
private theorem h34_36 : Mixed 99611 99623 := mixed_join (b:=99612) h34_35 h35_36
private theorem h33_36 : Mixed 99608 99623 := mixed_join (b:=99611) h33_34 h34_36
private theorem h30_36 : Mixed 99581 99623 := mixed_join (b:=99608) h30_33 h33_36
private theorem h24_36 : Mixed 99563 99623 := mixed_join (b:=99581) h24_30 h30_36
private theorem h36_37 : Mixed 99623 99624 := r99623
private theorem h37_38 : Mixed 99624 99643 := g99623
private theorem h38_39 : Mixed 99643 99644 := r99643
private theorem h37_39 : Mixed 99624 99644 := mixed_join (b:=99643) h37_38 h38_39
private theorem h36_39 : Mixed 99623 99644 := mixed_join (b:=99624) h36_37 h37_39
private theorem h39_40 : Mixed 99644 99661 := g99643
private theorem h40_41 : Mixed 99661 99662 := r99661
private theorem h41_42 : Mixed 99662 99667 := g99661
private theorem h40_42 : Mixed 99661 99667 := mixed_join (b:=99662) h40_41 h41_42
private theorem h39_42 : Mixed 99644 99667 := mixed_join (b:=99661) h39_40 h40_42
private theorem h36_42 : Mixed 99623 99667 := mixed_join (b:=99644) h36_39 h39_42
private theorem h42_43 : Mixed 99667 99668 := r99667
private theorem h43_44 : Mixed 99668 99679 := g99667
private theorem h44_45 : Mixed 99679 99680 := r99679
private theorem h43_45 : Mixed 99668 99680 := mixed_join (b:=99679) h43_44 h44_45
private theorem h42_45 : Mixed 99667 99680 := mixed_join (b:=99668) h42_43 h43_45
private theorem h45_46 : Mixed 99680 99689 := g99679
private theorem h46_47 : Mixed 99689 99690 := r99689
private theorem h47_48 : Mixed 99690 99707 := g99689
private theorem h46_48 : Mixed 99689 99707 := mixed_join (b:=99690) h46_47 h47_48
private theorem h45_48 : Mixed 99680 99707 := mixed_join (b:=99689) h45_46 h46_48
private theorem h42_48 : Mixed 99667 99707 := mixed_join (b:=99680) h42_45 h45_48
private theorem h36_48 : Mixed 99623 99707 := mixed_join (b:=99667) h36_42 h42_48
private theorem h24_48 : Mixed 99563 99707 := mixed_join (b:=99623) h24_36 h36_48
private theorem h0_48 : Mixed 99401 99707 := mixed_join (b:=99563) h0_24 h24_48
private theorem h48_49 : Mixed 99707 99708 := r99707
private theorem h49_50 : Mixed 99708 99709 := g99707
private theorem h50_51 : Mixed 99709 99710 := r99709
private theorem h49_51 : Mixed 99708 99710 := mixed_join (b:=99709) h49_50 h50_51
private theorem h48_51 : Mixed 99707 99710 := mixed_join (b:=99708) h48_49 h49_51
private theorem h51_52 : Mixed 99710 99713 := g99709
private theorem h52_53 : Mixed 99713 99714 := r99713
private theorem h53_54 : Mixed 99714 99719 := g99713
private theorem h52_54 : Mixed 99713 99719 := mixed_join (b:=99714) h52_53 h53_54
private theorem h51_54 : Mixed 99710 99719 := mixed_join (b:=99713) h51_52 h52_54
private theorem h48_54 : Mixed 99707 99719 := mixed_join (b:=99710) h48_51 h51_54
private theorem h54_55 : Mixed 99719 99720 := r99719
private theorem h55_56 : Mixed 99720 99721 := g99719
private theorem h56_57 : Mixed 99721 99722 := r99721
private theorem h55_57 : Mixed 99720 99722 := mixed_join (b:=99721) h55_56 h56_57
private theorem h54_57 : Mixed 99719 99722 := mixed_join (b:=99720) h54_55 h55_57
private theorem h57_58 : Mixed 99722 99733 := g99721
private theorem h58_59 : Mixed 99733 99734 := r99733
private theorem h59_60 : Mixed 99734 99761 := g99733
private theorem h58_60 : Mixed 99733 99761 := mixed_join (b:=99734) h58_59 h59_60
private theorem h57_60 : Mixed 99722 99761 := mixed_join (b:=99733) h57_58 h58_60
private theorem h54_60 : Mixed 99719 99761 := mixed_join (b:=99722) h54_57 h57_60
private theorem h48_60 : Mixed 99707 99761 := mixed_join (b:=99719) h48_54 h54_60
private theorem h60_61 : Mixed 99761 99762 := r99761
private theorem h61_62 : Mixed 99762 99767 := g99761
private theorem h62_63 : Mixed 99767 99768 := r99767
private theorem h61_63 : Mixed 99762 99768 := mixed_join (b:=99767) h61_62 h62_63
private theorem h60_63 : Mixed 99761 99768 := mixed_join (b:=99762) h60_61 h61_63
private theorem h63_64 : Mixed 99768 99787 := g99767
private theorem h64_65 : Mixed 99787 99788 := r99787
private theorem h65_66 : Mixed 99788 99793 := g99787
private theorem h64_66 : Mixed 99787 99793 := mixed_join (b:=99788) h64_65 h65_66
private theorem h63_66 : Mixed 99768 99793 := mixed_join (b:=99787) h63_64 h64_66
private theorem h60_66 : Mixed 99761 99793 := mixed_join (b:=99768) h60_63 h63_66
private theorem h66_67 : Mixed 99793 99794 := r99793
private theorem h67_68 : Mixed 99794 99809 := g99793
private theorem h68_69 : Mixed 99809 99810 := r99809
private theorem h67_69 : Mixed 99794 99810 := mixed_join (b:=99809) h67_68 h68_69
private theorem h66_69 : Mixed 99793 99810 := mixed_join (b:=99794) h66_67 h67_69
private theorem h69_70 : Mixed 99810 99817 := g99809
private theorem h70_71 : Mixed 99817 99818 := r99817
private theorem h71_72 : Mixed 99818 99823 := g99817
private theorem h70_72 : Mixed 99817 99823 := mixed_join (b:=99818) h70_71 h71_72
private theorem h69_72 : Mixed 99810 99823 := mixed_join (b:=99817) h69_70 h70_72
private theorem h66_72 : Mixed 99793 99823 := mixed_join (b:=99810) h66_69 h69_72
private theorem h60_72 : Mixed 99761 99823 := mixed_join (b:=99793) h60_66 h66_72
private theorem h48_72 : Mixed 99707 99823 := mixed_join (b:=99761) h48_60 h60_72
private theorem h72_73 : Mixed 99823 99824 := r99823
private theorem h73_74 : Mixed 99824 99829 := g99823
private theorem h74_75 : Mixed 99829 99830 := r99829
private theorem h73_75 : Mixed 99824 99830 := mixed_join (b:=99829) h73_74 h74_75
private theorem h72_75 : Mixed 99823 99830 := mixed_join (b:=99824) h72_73 h73_75
private theorem h75_76 : Mixed 99830 99833 := g99829
private theorem h76_77 : Mixed 99833 99834 := r99833
private theorem h77_78 : Mixed 99834 99839 := g99833
private theorem h76_78 : Mixed 99833 99839 := mixed_join (b:=99834) h76_77 h77_78
private theorem h75_78 : Mixed 99830 99839 := mixed_join (b:=99833) h75_76 h76_78
private theorem h72_78 : Mixed 99823 99839 := mixed_join (b:=99830) h72_75 h75_78
private theorem h78_79 : Mixed 99839 99840 := r99839
private theorem h79_80 : Mixed 99840 99859 := g99839
private theorem h80_81 : Mixed 99859 99860 := r99859
private theorem h79_81 : Mixed 99840 99860 := mixed_join (b:=99859) h79_80 h80_81
private theorem h78_81 : Mixed 99839 99860 := mixed_join (b:=99840) h78_79 h79_81
private theorem h81_82 : Mixed 99860 99871 := g99859
private theorem h82_83 : Mixed 99871 99872 := r99871
private theorem h83_84 : Mixed 99872 99877 := g99871
private theorem h82_84 : Mixed 99871 99877 := mixed_join (b:=99872) h82_83 h83_84
private theorem h81_84 : Mixed 99860 99877 := mixed_join (b:=99871) h81_82 h82_84
private theorem h78_84 : Mixed 99839 99877 := mixed_join (b:=99860) h78_81 h81_84
private theorem h72_84 : Mixed 99823 99877 := mixed_join (b:=99839) h72_78 h78_84
private theorem h84_85 : Mixed 99877 99878 := r99877
private theorem h85_86 : Mixed 99878 99881 := g99877
private theorem h86_87 : Mixed 99881 99882 := r99881
private theorem h85_87 : Mixed 99878 99882 := mixed_join (b:=99881) h85_86 h86_87
private theorem h84_87 : Mixed 99877 99882 := mixed_join (b:=99878) h84_85 h85_87
private theorem h87_88 : Mixed 99882 99901 := g99881
private theorem h88_89 : Mixed 99901 99902 := r99901
private theorem h89_90 : Mixed 99902 99907 := g99901
private theorem h88_90 : Mixed 99901 99907 := mixed_join (b:=99902) h88_89 h89_90
private theorem h87_90 : Mixed 99882 99907 := mixed_join (b:=99901) h87_88 h88_90
private theorem h84_90 : Mixed 99877 99907 := mixed_join (b:=99882) h84_87 h87_90
private theorem h90_91 : Mixed 99907 99908 := r99907
private theorem h91_92 : Mixed 99908 99923 := g99907
private theorem h92_93 : Mixed 99923 99924 := r99923
private theorem h91_93 : Mixed 99908 99924 := mixed_join (b:=99923) h91_92 h92_93
private theorem h90_93 : Mixed 99907 99924 := mixed_join (b:=99908) h90_91 h91_93
private theorem h93_94 : Mixed 99924 99929 := g99923
private theorem h94_95 : Mixed 99929 99930 := r99929
private theorem h95_96 : Mixed 99930 99961 := g99929
private theorem h94_96 : Mixed 99929 99961 := mixed_join (b:=99930) h94_95 h95_96
private theorem h93_96 : Mixed 99924 99961 := mixed_join (b:=99929) h93_94 h94_96
private theorem h90_96 : Mixed 99907 99961 := mixed_join (b:=99924) h90_93 h93_96
private theorem h84_96 : Mixed 99877 99961 := mixed_join (b:=99907) h84_90 h90_96
private theorem h72_96 : Mixed 99823 99961 := mixed_join (b:=99877) h72_84 h84_96
private theorem h48_96 : Mixed 99707 99961 := mixed_join (b:=99823) h48_72 h72_96
private theorem h0_96 : Mixed 99401 99961 := mixed_join (b:=99707) h0_48 h48_96
public theorem rows : Mixed 99401 99961 := h0_96
end ButheNumeric.Rect.RectGroup201
