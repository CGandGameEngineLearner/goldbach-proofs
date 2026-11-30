module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup170
private theorem s82457x0_1 : Sum (candidate 82457) 1 144 (-451) := checked (by decide +kernel)
private theorem p82457x0_1 : Sum (page 82457) 0 32 11149 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82457x1_2 : Sum (page 82457) 32 32 (-8970) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82457x2_3 : Sum (page 82457) 64 18 (-2591) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82457x1_3 : Sum (page 82457) 32 50 (-11561) := join (a:=32) (n:=32) (m:=18) (z:=(-8970)) (w:=(-2591)) p82457x1_2 p82457x2_3
private theorem p82457x0_3 : Sum (page 82457) 0 82 (-412) := join (a:=0) (n:=32) (m:=50) (z:=11149) (w:=(-11561)) p82457x0_1 p82457x1_3
private theorem r82457 : Mixed 82457 82458 := rect_one (certify (K:=144) (blocks:=82) (s:=(-451)) (t:=(-412)) (by decide +kernel) s82457x0_1 p82457x0_3 (by decide +kernel))
private theorem g82457 : Mixed 82458 82463 := from_sparse (skip_interval (n:=5) (w:=0x2018101a02) (by decide +kernel))
private theorem s82463x0_1 : Sum (candidate 82463) 1 144 (-414) := checked (by decide +kernel)
private theorem p82463x0_1 : Sum (page 82463) 0 32 11140 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82463x1_2 : Sum (page 82463) 32 32 (-8978) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82463x2_3 : Sum (page 82463) 64 18 (-2611) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82463x1_3 : Sum (page 82463) 32 50 (-11589) := join (a:=32) (n:=32) (m:=18) (z:=(-8978)) (w:=(-2611)) p82463x1_2 p82463x2_3
private theorem p82463x0_3 : Sum (page 82463) 0 82 (-449) := join (a:=0) (n:=32) (m:=50) (z:=11140) (w:=(-11589)) p82463x0_1 p82463x1_3
private theorem r82463 : Mixed 82463 82464 := rect_one (certify (K:=144) (blocks:=82) (s:=(-414)) (t:=(-449)) (by decide +kernel) s82463x0_1 p82463x0_3 (by decide +kernel))
private theorem g82463 : Mixed 82464 82469 := from_sparse (skip_interval (n:=5) (w:=0x4048080a20) (by decide +kernel))
private theorem s82469x0_1 : Sum (candidate 82469) 1 144 (-419) := checked (by decide +kernel)
private theorem p82469x0_1 : Sum (page 82469) 0 32 11111 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82469x1_2 : Sum (page 82469) 32 32 (-8970) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82469x2_3 : Sum (page 82469) 64 18 (-2585) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82469x1_3 : Sum (page 82469) 32 50 (-11555) := join (a:=32) (n:=32) (m:=18) (z:=(-8970)) (w:=(-2585)) p82469x1_2 p82469x2_3
private theorem p82469x0_3 : Sum (page 82469) 0 82 (-444) := join (a:=0) (n:=32) (m:=50) (z:=11111) (w:=(-11555)) p82469x0_1 p82469x1_3
private theorem r82469 : Mixed 82469 82470 := rect_one (certify (K:=144) (blocks:=82) (s:=(-419)) (t:=(-444)) (by decide +kernel) s82469x0_1 p82469x0_3 (by decide +kernel))
private theorem g82469 : Mixed 82470 82471 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s82471x0_1 : Sum (candidate 82471) 1 144 (-404) := checked (by decide +kernel)
private theorem p82471x0_1 : Sum (page 82471) 0 32 11111 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82471x1_2 : Sum (page 82471) 32 32 (-8977) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82471x2_3 : Sum (page 82471) 64 18 (-2593) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82471x1_3 : Sum (page 82471) 32 50 (-11570) := join (a:=32) (n:=32) (m:=18) (z:=(-8977)) (w:=(-2593)) p82471x1_2 p82471x2_3
private theorem p82471x0_3 : Sum (page 82471) 0 82 (-459) := join (a:=0) (n:=32) (m:=50) (z:=11111) (w:=(-11570)) p82471x0_1 p82471x1_3
private theorem r82471 : Mixed 82471 82472 := rect_one (certify (K:=144) (blocks:=82) (s:=(-404)) (t:=(-459)) (by decide +kernel) s82471x0_1 p82471x0_3 (by decide +kernel))
private theorem g82471 : Mixed 82472 82483 := from_sparse (skip_interval (n:=11) (w:=0x80e100180886040c8080608) (by decide +kernel))
private theorem s82483x0_1 : Sum (candidate 82483) 1 144 (-449) := checked (by decide +kernel)
private theorem p82483x0_1 : Sum (page 82483) 0 32 11136 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82483x1_2 : Sum (page 82483) 32 32 (-8949) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82483x2_3 : Sum (page 82483) 64 18 (-2601) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82483x1_3 : Sum (page 82483) 32 50 (-11550) := join (a:=32) (n:=32) (m:=18) (z:=(-8949)) (w:=(-2601)) p82483x1_2 p82483x2_3
private theorem p82483x0_3 : Sum (page 82483) 0 82 (-414) := join (a:=0) (n:=32) (m:=50) (z:=11136) (w:=(-11550)) p82483x0_1 p82483x1_3
private theorem r82483 : Mixed 82483 82484 := rect_one (certify (K:=144) (blocks:=82) (s:=(-449)) (t:=(-414)) (by decide +kernel) s82483x0_1 p82483x0_3 (by decide +kernel))
private theorem g82483 : Mixed 82484 82487 := from_sparse (skip_interval (n:=3) (w:=0x83604) (by decide +kernel))
private theorem s82487x0_1 : Sum (candidate 82487) 1 144 (-436) := checked (by decide +kernel)
private theorem p82487x0_1 : Sum (page 82487) 0 32 11147 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82487x1_2 : Sum (page 82487) 32 32 (-8970) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82487x2_3 : Sum (page 82487) 64 18 (-2604) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82487x1_3 : Sum (page 82487) 32 50 (-11574) := join (a:=32) (n:=32) (m:=18) (z:=(-8970)) (w:=(-2604)) p82487x1_2 p82487x2_3
private theorem p82487x0_3 : Sum (page 82487) 0 82 (-427) := join (a:=0) (n:=32) (m:=50) (z:=11147) (w:=(-11574)) p82487x0_1 p82487x1_3
private theorem r82487 : Mixed 82487 82488 := rect_one (certify (K:=144) (blocks:=82) (s:=(-436)) (t:=(-427)) (by decide +kernel) s82487x0_1 p82487x0_3 (by decide +kernel))
private theorem g82487 : Mixed 82488 82493 := from_sparse (skip_interval (n:=5) (w:=0x4018081608) (by decide +kernel))
private theorem s82493x0_1 : Sum (candidate 82493) 1 144 (-474) := checked (by decide +kernel)
private theorem p82493x0_1 : Sum (page 82493) 0 32 11190 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82493x1_2 : Sum (page 82493) 32 32 (-8980) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82493x2_3 : Sum (page 82493) 64 18 (-2599) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82493x1_3 : Sum (page 82493) 32 50 (-11579) := join (a:=32) (n:=32) (m:=18) (z:=(-8980)) (w:=(-2599)) p82493x1_2 p82493x2_3
private theorem p82493x0_3 : Sum (page 82493) 0 82 (-389) := join (a:=0) (n:=32) (m:=50) (z:=11190) (w:=(-11579)) p82493x0_1 p82493x1_3
private theorem r82493 : Mixed 82493 82494 := rect_one (certify (K:=144) (blocks:=82) (s:=(-474)) (t:=(-389)) (by decide +kernel) s82493x0_1 p82493x0_3 (by decide +kernel))
private theorem g82493 : Mixed 82494 82499 := from_sparse (skip_interval (n:=5) (w:=0x2019000a02) (by decide +kernel))
private theorem s82499x0_1 : Sum (candidate 82499) 1 144 (-445) := checked (by decide +kernel)
private theorem p82499x0_1 : Sum (page 82499) 0 32 11190 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82499x1_2 : Sum (page 82499) 32 32 (-9009) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82499x2_3 : Sum (page 82499) 64 18 (-2599) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82499x1_3 : Sum (page 82499) 32 50 (-11608) := join (a:=32) (n:=32) (m:=18) (z:=(-9009)) (w:=(-2599)) p82499x1_2 p82499x2_3
private theorem p82499x0_3 : Sum (page 82499) 0 82 (-418) := join (a:=0) (n:=32) (m:=50) (z:=11190) (w:=(-11608)) p82499x0_1 p82499x1_3
private theorem r82499 : Mixed 82499 82500 := rect_one (certify (K:=144) (blocks:=82) (s:=(-445)) (t:=(-418)) (by decide +kernel) s82499x0_1 p82499x0_3 (by decide +kernel))
private theorem g82499 : Mixed 82500 82507 := from_sparse (skip_interval (n:=7) (w:=0x80a08048082204) (by decide +kernel))
private theorem s82507x0_1 : Sum (candidate 82507) 1 144 (-450) := checked (by decide +kernel)
private theorem p82507x0_1 : Sum (page 82507) 0 32 11225 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82507x1_2 : Sum (page 82507) 32 32 (-9035) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82507x2_3 : Sum (page 82507) 64 18 (-2603) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82507x1_3 : Sum (page 82507) 32 50 (-11638) := join (a:=32) (n:=32) (m:=18) (z:=(-9035)) (w:=(-2603)) p82507x1_2 p82507x2_3
private theorem p82507x0_3 : Sum (page 82507) 0 82 (-413) := join (a:=0) (n:=32) (m:=50) (z:=11225) (w:=(-11638)) p82507x0_1 p82507x1_3
private theorem r82507 : Mixed 82507 82508 := rect_one (certify (K:=144) (blocks:=82) (s:=(-450)) (t:=(-413)) (by decide +kernel) s82507x0_1 p82507x0_3 (by decide +kernel))
private theorem g82507 : Mixed 82508 82529 := from_sparse (skip_interval (n:=21) (w:=0x2001808320403808120859808260401808da10058080604) (by decide +kernel))
private theorem s82529x0_1 : Sum (candidate 82529) 1 144 (-483) := checked (by decide +kernel)
private theorem p82529x0_1 : Sum (page 82529) 0 32 11216 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82529x1_2 : Sum (page 82529) 32 32 (-8983) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82529x2_3 : Sum (page 82529) 64 18 (-2613) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82529x1_3 : Sum (page 82529) 32 50 (-11596) := join (a:=32) (n:=32) (m:=18) (z:=(-8983)) (w:=(-2613)) p82529x1_2 p82529x2_3
private theorem p82529x0_3 : Sum (page 82529) 0 82 (-380) := join (a:=0) (n:=32) (m:=50) (z:=11216) (w:=(-11596)) p82529x0_1 p82529x1_3
private theorem r82529 : Mixed 82529 82530 := rect_one (certify (K:=144) (blocks:=82) (s:=(-483)) (t:=(-380)) (by decide +kernel) s82529x0_1 p82529x0_3 (by decide +kernel))
private theorem g82529 : Mixed 82530 82531 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s82531x0_1 : Sum (candidate 82531) 1 144 (-486) := checked (by decide +kernel)
private theorem p82531x0_1 : Sum (page 82531) 0 32 11214 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82531x1_2 : Sum (page 82531) 32 32 (-8984) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82531x2_3 : Sum (page 82531) 64 18 (-2607) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82531x1_3 : Sum (page 82531) 32 50 (-11591) := join (a:=32) (n:=32) (m:=18) (z:=(-8984)) (w:=(-2607)) p82531x1_2 p82531x2_3
private theorem p82531x0_3 : Sum (page 82531) 0 82 (-377) := join (a:=0) (n:=32) (m:=50) (z:=11214) (w:=(-11591)) p82531x0_1 p82531x1_3
private theorem r82531 : Mixed 82531 82532 := rect_one (certify (K:=144) (blocks:=82) (s:=(-486)) (t:=(-377)) (by decide +kernel) s82531x0_1 p82531x0_3 (by decide +kernel))
private theorem g82531 : Mixed 82532 82549 := from_sparse (skip_interval (n:=17) (w:=0x40b8080610628087604288080e08028080604) (by decide +kernel))
private theorem s82549x0_1 : Sum (candidate 82549) 1 144 (-488) := checked (by decide +kernel)
private theorem p82549x0_1 : Sum (page 82549) 0 32 11189 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82549x1_2 : Sum (page 82549) 32 32 (-8996) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82549x2_3 : Sum (page 82549) 64 18 (-2568) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82549x1_3 : Sum (page 82549) 32 50 (-11564) := join (a:=32) (n:=32) (m:=18) (z:=(-8996)) (w:=(-2568)) p82549x1_2 p82549x2_3
private theorem p82549x0_3 : Sum (page 82549) 0 82 (-375) := join (a:=0) (n:=32) (m:=50) (z:=11189) (w:=(-11564)) p82549x0_1 p82549x1_3
private theorem r82549 : Mixed 82549 82550 := rect_one (certify (K:=144) (blocks:=82) (s:=(-488)) (t:=(-375)) (by decide +kernel) s82549x0_1 p82549x0_3 (by decide +kernel))
private theorem g82549 : Mixed 82550 82559 := from_sparse (skip_interval (n:=9) (w:=0x2048100a020f8200602) (by decide +kernel))
private theorem s82559x0_1 : Sum (candidate 82559) 1 144 (-471) := checked (by decide +kernel)
private theorem p82559x0_1 : Sum (page 82559) 0 32 11120 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82559x1_2 : Sum (page 82559) 32 32 (-8965) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82559x2_3 : Sum (page 82559) 64 18 (-2547) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82559x1_3 : Sum (page 82559) 32 50 (-11512) := join (a:=32) (n:=32) (m:=18) (z:=(-8965)) (w:=(-2547)) p82559x1_2 p82559x2_3
private theorem p82559x0_3 : Sum (page 82559) 0 82 (-392) := join (a:=0) (n:=32) (m:=50) (z:=11120) (w:=(-11512)) p82559x0_1 p82559x1_3
private theorem r82559 : Mixed 82559 82560 := rect_one (certify (K:=144) (blocks:=82) (s:=(-471)) (t:=(-392)) (by decide +kernel) s82559x0_1 p82559x0_3 (by decide +kernel))
private theorem g82559 : Mixed 82560 82561 := from_sparse (skip_interval (n:=1) (w:=0x80) (by decide +kernel))
private theorem s82561x0_1 : Sum (candidate 82561) 1 144 (-434) := checked (by decide +kernel)
private theorem p82561x0_1 : Sum (page 82561) 0 32 11083 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82561x1_2 : Sum (page 82561) 32 32 (-8958) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82561x2_3 : Sum (page 82561) 64 18 (-2554) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82561x1_3 : Sum (page 82561) 32 50 (-11512) := join (a:=32) (n:=32) (m:=18) (z:=(-8958)) (w:=(-2554)) p82561x1_2 p82561x2_3
private theorem p82561x0_3 : Sum (page 82561) 0 82 (-429) := join (a:=0) (n:=32) (m:=50) (z:=11083) (w:=(-11512)) p82561x0_1 p82561x1_3
private theorem r82561 : Mixed 82561 82562 := rect_one (certify (K:=144) (blocks:=82) (s:=(-434)) (t:=(-429)) (by decide +kernel) s82561x0_1 p82561x0_3 (by decide +kernel))
private theorem g82561 : Mixed 82562 82567 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s82567x0_1 : Sum (candidate 82567) 1 144 (-443) := checked (by decide +kernel)
private theorem p82567x0_1 : Sum (page 82567) 0 32 11109 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82567x1_2 : Sum (page 82567) 32 32 (-8964) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82567x2_3 : Sum (page 82567) 64 18 (-2565) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82567x1_3 : Sum (page 82567) 32 50 (-11529) := join (a:=32) (n:=32) (m:=18) (z:=(-8964)) (w:=(-2565)) p82567x1_2 p82567x2_3
private theorem p82567x0_3 : Sum (page 82567) 0 82 (-420) := join (a:=0) (n:=32) (m:=50) (z:=11109) (w:=(-11529)) p82567x0_1 p82567x1_3
private theorem r82567 : Mixed 82567 82568 := rect_one (certify (K:=144) (blocks:=82) (s:=(-443)) (t:=(-420)) (by decide +kernel) s82567x0_1 p82567x0_3 (by decide +kernel))
private theorem g82567 : Mixed 82568 82571 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s82571x0_1 : Sum (candidate 82571) 1 144 (-436) := checked (by decide +kernel)
private theorem p82571x0_1 : Sum (page 82571) 0 32 11105 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82571x1_2 : Sum (page 82571) 32 32 (-8969) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82571x2_3 : Sum (page 82571) 64 18 (-2563) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82571x1_3 : Sum (page 82571) 32 50 (-11532) := join (a:=32) (n:=32) (m:=18) (z:=(-8969)) (w:=(-2563)) p82571x1_2 p82571x2_3
private theorem p82571x0_3 : Sum (page 82571) 0 82 (-427) := join (a:=0) (n:=32) (m:=50) (z:=11105) (w:=(-11532)) p82571x0_1 p82571x1_3
private theorem r82571 : Mixed 82571 82572 := rect_one (certify (K:=144) (blocks:=82) (s:=(-436)) (t:=(-427)) (by decide +kernel) s82571x0_1 p82571x0_3 (by decide +kernel))
private theorem g82571 : Mixed 82572 82591 := from_sparse (skip_interval (n:=19) (w:=0x81a04018080a08868080604038081610048088e04) (by decide +kernel))
private theorem s82591x0_1 : Sum (candidate 82591) 1 144 (-462) := checked (by decide +kernel)
private theorem p82591x0_1 : Sum (page 82591) 0 32 11114 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82591x1_2 : Sum (page 82591) 32 32 (-8934) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82591x2_3 : Sum (page 82591) 64 18 (-2581) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82591x1_3 : Sum (page 82591) 32 50 (-11515) := join (a:=32) (n:=32) (m:=18) (z:=(-8934)) (w:=(-2581)) p82591x1_2 p82591x2_3
private theorem p82591x0_3 : Sum (page 82591) 0 82 (-401) := join (a:=0) (n:=32) (m:=50) (z:=11114) (w:=(-11515)) p82591x0_1 p82591x1_3
private theorem r82591 : Mixed 82591 82592 := rect_one (certify (K:=144) (blocks:=82) (s:=(-462)) (t:=(-401)) (by decide +kernel) s82591x0_1 p82591x0_3 (by decide +kernel))
private theorem g82591 : Mixed 82592 82601 := from_sparse (skip_interval (n:=9) (w:=0x8018092e04028083620) (by decide +kernel))
private theorem s82601x0_1 : Sum (candidate 82601) 1 144 (-429) := checked (by decide +kernel)
private theorem p82601x0_1 : Sum (page 82601) 0 32 11132 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82601x1_2 : Sum (page 82601) 32 32 (-8978) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82601x2_3 : Sum (page 82601) 64 18 (-2588) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82601x1_3 : Sum (page 82601) 32 50 (-11566) := join (a:=32) (n:=32) (m:=18) (z:=(-8978)) (w:=(-2588)) p82601x1_2 p82601x2_3
private theorem p82601x0_3 : Sum (page 82601) 0 82 (-434) := join (a:=0) (n:=32) (m:=50) (z:=11132) (w:=(-11566)) p82601x0_1 p82601x1_3
private theorem r82601 : Mixed 82601 82602 := rect_one (certify (K:=144) (blocks:=82) (s:=(-429)) (t:=(-434)) (by decide +kernel) s82601x0_1 p82601x0_3 (by decide +kernel))
private theorem g82601 : Mixed 82602 82609 := from_sparse (skip_interval (n:=7) (w:=0x400e02018102202) (by decide +kernel))
private theorem s82609x0_1 : Sum (candidate 82609) 1 144 (-429) := checked (by decide +kernel)
private theorem p82609x0_1 : Sum (page 82609) 0 32 11147 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82609x1_2 : Sum (page 82609) 32 32 (-8976) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82609x2_3 : Sum (page 82609) 64 18 (-2605) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82609x1_3 : Sum (page 82609) 32 50 (-11581) := join (a:=32) (n:=32) (m:=18) (z:=(-8976)) (w:=(-2605)) p82609x1_2 p82609x2_3
private theorem p82609x0_3 : Sum (page 82609) 0 82 (-434) := join (a:=0) (n:=32) (m:=50) (z:=11147) (w:=(-11581)) p82609x0_1 p82609x1_3
private theorem r82609 : Mixed 82609 82610 := rect_one (certify (K:=144) (blocks:=82) (s:=(-429)) (t:=(-434)) (by decide +kernel) s82609x0_1 p82609x0_3 (by decide +kernel))
private theorem g82609 : Mixed 82610 82613 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s82613x0_1 : Sum (candidate 82613) 1 144 (-412) := checked (by decide +kernel)
private theorem p82613x0_1 : Sum (page 82613) 0 32 11141 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82613x1_2 : Sum (page 82613) 32 32 (-8980) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82613x2_3 : Sum (page 82613) 64 18 (-2612) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82613x1_3 : Sum (page 82613) 32 50 (-11592) := join (a:=32) (n:=32) (m:=18) (z:=(-8980)) (w:=(-2612)) p82613x1_2 p82613x2_3
private theorem p82613x0_3 : Sum (page 82613) 0 82 (-451) := join (a:=0) (n:=32) (m:=50) (z:=11141) (w:=(-11592)) p82613x0_1 p82613x1_3
private theorem r82613 : Mixed 82613 82614 := rect_one (certify (K:=144) (blocks:=82) (s:=(-412)) (t:=(-451)) (by decide +kernel) s82613x0_1 p82613x0_3 (by decide +kernel))
private theorem g82613 : Mixed 82614 82619 := from_sparse (skip_interval (n:=5) (w:=0x2018200a02) (by decide +kernel))
private theorem s82619x0_1 : Sum (candidate 82619) 1 144 (-386) := checked (by decide +kernel)
private theorem p82619x0_1 : Sum (page 82619) 0 32 11093 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82619x1_2 : Sum (page 82619) 32 32 (-8979) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82619x2_3 : Sum (page 82619) 64 18 (-2591) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82619x1_3 : Sum (page 82619) 32 50 (-11570) := join (a:=32) (n:=32) (m:=18) (z:=(-8979)) (w:=(-2591)) p82619x1_2 p82619x2_3
private theorem p82619x0_3 : Sum (page 82619) 0 82 (-477) := join (a:=0) (n:=32) (m:=50) (z:=11093) (w:=(-11570)) p82619x0_1 p82619x1_3
private theorem r82619 : Mixed 82619 82620 := rect_one (certify (K:=144) (blocks:=82) (s:=(-386)) (t:=(-477)) (by decide +kernel) s82619x0_1 p82619x0_3 (by decide +kernel))
private theorem g82619 : Mixed 82620 82633 := from_sparse (skip_interval (n:=13) (w:=0x80980812041a808fa40018080e04) (by decide +kernel))
private theorem s82633x0_1 : Sum (candidate 82633) 1 144 (-372) := checked (by decide +kernel)
private theorem p82633x0_1 : Sum (page 82633) 0 32 11105 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82633x1_2 : Sum (page 82633) 32 32 (-9018) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82633x2_3 : Sum (page 82633) 64 18 (-2578) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82633x1_3 : Sum (page 82633) 32 50 (-11596) := join (a:=32) (n:=32) (m:=18) (z:=(-9018)) (w:=(-2578)) p82633x1_2 p82633x2_3
private theorem p82633x0_3 : Sum (page 82633) 0 82 (-491) := join (a:=0) (n:=32) (m:=50) (z:=11105) (w:=(-11596)) p82633x0_1 p82633x1_3
private theorem r82633 : Mixed 82633 82634 := rect_one (certify (K:=144) (blocks:=82) (s:=(-372)) (t:=(-491)) (by decide +kernel) s82633x0_1 p82633x0_3 (by decide +kernel))
private theorem g82633 : Mixed 82634 82651 := from_sparse (skip_interval (n:=17) (w:=0x203820360202810f202018402e02088100602) (by decide +kernel))
private theorem s82651x0_1 : Sum (candidate 82651) 1 144 (-394) := checked (by decide +kernel)
private theorem p82651x0_1 : Sum (page 82651) 0 32 11082 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82651x1_2 : Sum (page 82651) 32 32 (-8981) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82651x2_3 : Sum (page 82651) 64 18 (-2570) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82651x1_3 : Sum (page 82651) 32 50 (-11551) := join (a:=32) (n:=32) (m:=18) (z:=(-8981)) (w:=(-2570)) p82651x1_2 p82651x2_3
private theorem p82651x0_3 : Sum (page 82651) 0 82 (-469) := join (a:=0) (n:=32) (m:=50) (z:=11082) (w:=(-11551)) p82651x0_1 p82651x1_3
private theorem r82651 : Mixed 82651 82652 := rect_one (certify (K:=144) (blocks:=82) (s:=(-394)) (t:=(-469)) (by decide +kernel) s82651x0_1 p82651x0_3 (by decide +kernel))
private theorem g82651 : Mixed 82652 82657 := from_sparse (skip_interval (n:=5) (w:=0x20028080604) (by decide +kernel))
private theorem s82657x0_1 : Sum (candidate 82657) 1 144 (-387) := checked (by decide +kernel)
private theorem p82657x0_1 : Sum (page 82657) 0 32 11106 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82657x1_2 : Sum (page 82657) 32 32 (-9006) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82657x2_3 : Sum (page 82657) 64 18 (-2576) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82657x1_3 : Sum (page 82657) 32 50 (-11582) := join (a:=32) (n:=32) (m:=18) (z:=(-9006)) (w:=(-2576)) p82657x1_2 p82657x2_3
private theorem p82657x0_3 : Sum (page 82657) 0 82 (-476) := join (a:=0) (n:=32) (m:=50) (z:=11106) (w:=(-11582)) p82657x0_1 p82657x1_3
private theorem r82657 : Mixed 82657 82658 := rect_one (certify (K:=144) (blocks:=82) (s:=(-387)) (t:=(-476)) (by decide +kernel) s82657x0_1 p82657x0_3 (by decide +kernel))
private theorem g82657 : Mixed 82658 82699 := from_sparse (skip_interval (n:=41) (w:=0x2148200602068100e0201c0016020281012022c8203a02018103202178400602728101a0204821e202418100602) (by decide +kernel))
private theorem s82699x0_1 : Sum (candidate 82699) 1 144 (-377) := checked (by decide +kernel)
private theorem p82699x0_1 : Sum (page 82699) 0 32 11188 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82699x1_2 : Sum (page 82699) 32 32 (-9100) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82699x2_3 : Sum (page 82699) 64 18 (-2574) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82699x1_3 : Sum (page 82699) 32 50 (-11674) := join (a:=32) (n:=32) (m:=18) (z:=(-9100)) (w:=(-2574)) p82699x1_2 p82699x2_3
private theorem p82699x0_3 : Sum (page 82699) 0 82 (-486) := join (a:=0) (n:=32) (m:=50) (z:=11188) (w:=(-11674)) p82699x0_1 p82699x1_3
private theorem r82699 : Mixed 82699 82700 := rect_one (certify (K:=144) (blocks:=82) (s:=(-377)) (t:=(-486)) (by decide +kernel) s82699x0_1 p82699x0_3 (by decide +kernel))
private theorem g82699 : Mixed 82700 82721 := from_sparse (skip_interval (n:=21) (w:=0x20048096a04028080608358081604018080a105f808a204) (by decide +kernel))
private theorem s82721x0_1 : Sum (candidate 82721) 1 143 (-365) := checked (by decide +kernel)
private theorem p82721x0_1 : Sum (page 82721) 0 32 11143 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82721x1_2 : Sum (page 82721) 32 32 (-9045) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82721x2_3 : Sum (page 82721) 64 18 (-2590) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82721x1_3 : Sum (page 82721) 32 50 (-11635) := join (a:=32) (n:=32) (m:=18) (z:=(-9045)) (w:=(-2590)) p82721x1_2 p82721x2_3
private theorem p82721x0_3 : Sum (page 82721) 0 82 (-492) := join (a:=0) (n:=32) (m:=50) (z:=11143) (w:=(-11635)) p82721x0_1 p82721x1_3
private theorem r82721 : Mixed 82721 82722 := rect_one (certify (K:=143) (blocks:=82) (s:=(-365)) (t:=(-492)) (by decide +kernel) s82721x0_1 p82721x0_3 (by decide +kernel))
private theorem g82721 : Mixed 82722 82723 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s82723x0_1 : Sum (candidate 82723) 1 143 (-350) := checked (by decide +kernel)
private theorem p82723x0_1 : Sum (page 82723) 0 32 11162 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82723x1_2 : Sum (page 82723) 32 32 (-9071) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82723x2_3 : Sum (page 82723) 64 18 (-2598) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82723x1_3 : Sum (page 82723) 32 50 (-11669) := join (a:=32) (n:=32) (m:=18) (z:=(-9071)) (w:=(-2598)) p82723x1_2 p82723x2_3
private theorem p82723x0_3 : Sum (page 82723) 0 82 (-507) := join (a:=0) (n:=32) (m:=50) (z:=11162) (w:=(-11669)) p82723x0_1 p82723x1_3
private theorem r82723 : Mixed 82723 82724 := rect_one (certify (K:=143) (blocks:=82) (s:=(-350)) (t:=(-507)) (by decide +kernel) s82723x0_1 p82723x0_3 (by decide +kernel))
private theorem g82723 : Mixed 82724 82727 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s82727x0_1 : Sum (candidate 82727) 1 143 (-373) := checked (by decide +kernel)
private theorem p82727x0_1 : Sum (page 82727) 0 32 11149 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82727x1_2 : Sum (page 82727) 32 32 (-9052) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82727x2_3 : Sum (page 82727) 64 18 (-2581) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82727x1_3 : Sum (page 82727) 32 50 (-11633) := join (a:=32) (n:=32) (m:=18) (z:=(-9052)) (w:=(-2581)) p82727x1_2 p82727x2_3
private theorem p82727x0_3 : Sum (page 82727) 0 82 (-484) := join (a:=0) (n:=32) (m:=50) (z:=11149) (w:=(-11633)) p82727x0_1 p82727x1_3
private theorem r82727 : Mixed 82727 82728 := rect_one (certify (K:=143) (blocks:=82) (s:=(-373)) (t:=(-484)) (by decide +kernel) s82727x0_1 p82727x0_3 (by decide +kernel))
private theorem g82727 : Mixed 82728 82729 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s82729x0_1 : Sum (candidate 82729) 1 143 (-382) := checked (by decide +kernel)
private theorem p82729x0_1 : Sum (page 82729) 0 32 11154 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82729x1_2 : Sum (page 82729) 32 32 (-9047) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82729x2_3 : Sum (page 82729) 64 18 (-2582) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82729x1_3 : Sum (page 82729) 32 50 (-11629) := join (a:=32) (n:=32) (m:=18) (z:=(-9047)) (w:=(-2582)) p82729x1_2 p82729x2_3
private theorem p82729x0_3 : Sum (page 82729) 0 82 (-475) := join (a:=0) (n:=32) (m:=50) (z:=11154) (w:=(-11629)) p82729x0_1 p82729x1_3
private theorem r82729 : Mixed 82729 82730 := rect_one (certify (K:=143) (blocks:=82) (s:=(-382)) (t:=(-475)) (by decide +kernel) s82729x0_1 p82729x0_3 (by decide +kernel))
private theorem g82729 : Mixed 82730 82757 := from_sparse (skip_interval (n:=27) (w:=0x10360205900a602018100e02028200602308102202048400a02038100602) (by decide +kernel))
private theorem s82757x0_1 : Sum (candidate 82757) 1 143 (-412) := checked (by decide +kernel)
private theorem p82757x0_1 : Sum (page 82757) 0 32 11112 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82757x1_2 : Sum (page 82757) 32 32 (-8996) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82757x2_3 : Sum (page 82757) 64 18 (-2561) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82757x1_3 : Sum (page 82757) 32 50 (-11557) := join (a:=32) (n:=32) (m:=18) (z:=(-8996)) (w:=(-2561)) p82757x1_2 p82757x2_3
private theorem p82757x0_3 : Sum (page 82757) 0 82 (-445) := join (a:=0) (n:=32) (m:=50) (z:=11112) (w:=(-11557)) p82757x0_1 p82757x1_3
private theorem r82757 : Mixed 82757 82758 := rect_one (certify (K:=143) (blocks:=82) (s:=(-412)) (t:=(-445)) (by decide +kernel) s82757x0_1 p82757x0_3 (by decide +kernel))
private theorem g82757 : Mixed 82758 82759 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s82759x0_1 : Sum (candidate 82759) 1 143 (-432) := checked (by decide +kernel)
private theorem p82759x0_1 : Sum (page 82759) 0 32 11113 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82759x1_2 : Sum (page 82759) 32 32 (-8978) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82759x2_3 : Sum (page 82759) 64 18 (-2560) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82759x1_3 : Sum (page 82759) 32 50 (-11538) := join (a:=32) (n:=32) (m:=18) (z:=(-8978)) (w:=(-2560)) p82759x1_2 p82759x2_3
private theorem p82759x0_3 : Sum (page 82759) 0 82 (-425) := join (a:=0) (n:=32) (m:=50) (z:=11113) (w:=(-11538)) p82759x0_1 p82759x1_3
private theorem r82759 : Mixed 82759 82760 := rect_one (certify (K:=143) (blocks:=82) (s:=(-432)) (t:=(-425)) (by decide +kernel) s82759x0_1 p82759x0_3 (by decide +kernel))
private theorem g82759 : Mixed 82760 82763 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s82763x0_1 : Sum (candidate 82763) 1 143 (-446) := checked (by decide +kernel)
private theorem p82763x0_1 : Sum (page 82763) 0 32 11108 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82763x1_2 : Sum (page 82763) 32 32 (-8955) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82763x2_3 : Sum (page 82763) 64 18 (-2564) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82763x1_3 : Sum (page 82763) 32 50 (-11519) := join (a:=32) (n:=32) (m:=18) (z:=(-8955)) (w:=(-2564)) p82763x1_2 p82763x2_3
private theorem p82763x0_3 : Sum (page 82763) 0 82 (-411) := join (a:=0) (n:=32) (m:=50) (z:=11108) (w:=(-11519)) p82763x0_1 p82763x1_3
private theorem r82763 : Mixed 82763 82764 := rect_one (certify (K:=143) (blocks:=82) (s:=(-446)) (t:=(-411)) (by decide +kernel) s82763x0_1 p82763x0_3 (by decide +kernel))
private theorem g82763 : Mixed 82764 82781 := from_sparse (skip_interval (n:=17) (w:=0x4018082e080c8081204068084a10018080a04) (by decide +kernel))
private theorem s82781x0_1 : Sum (candidate 82781) 1 143 (-436) := checked (by decide +kernel)
private theorem p82781x0_1 : Sum (page 82781) 0 32 11096 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82781x1_2 : Sum (page 82781) 32 32 (-8936) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82781x2_3 : Sum (page 82781) 64 18 (-2581) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82781x1_3 : Sum (page 82781) 32 50 (-11517) := join (a:=32) (n:=32) (m:=18) (z:=(-8936)) (w:=(-2581)) p82781x1_2 p82781x2_3
private theorem p82781x0_3 : Sum (page 82781) 0 82 (-421) := join (a:=0) (n:=32) (m:=50) (z:=11096) (w:=(-11517)) p82781x0_1 p82781x1_3
private theorem r82781 : Mixed 82781 82782 := rect_one (certify (K:=143) (blocks:=82) (s:=(-436)) (t:=(-421)) (by decide +kernel) s82781x0_1 p82781x0_3 (by decide +kernel))
private theorem g82781 : Mixed 82782 82787 := from_sparse (skip_interval (n:=5) (w:=0x2018802602) (by decide +kernel))
private theorem s82787x0_1 : Sum (candidate 82787) 1 143 (-429) := checked (by decide +kernel)
private theorem p82787x0_1 : Sum (page 82787) 0 32 11073 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82787x1_2 : Sum (page 82787) 32 32 (-8922) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82787x2_3 : Sum (page 82787) 64 18 (-2579) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82787x1_3 : Sum (page 82787) 32 50 (-11501) := join (a:=32) (n:=32) (m:=18) (z:=(-8922)) (w:=(-2579)) p82787x1_2 p82787x2_3
private theorem p82787x0_3 : Sum (page 82787) 0 82 (-428) := join (a:=0) (n:=32) (m:=50) (z:=11073) (w:=(-11501)) p82787x0_1 p82787x1_3
private theorem r82787 : Mixed 82787 82788 := rect_one (certify (K:=143) (blocks:=82) (s:=(-429)) (t:=(-428)) (by decide +kernel) s82787x0_1 p82787x0_3 (by decide +kernel))
private theorem g82787 : Mixed 82788 82793 := from_sparse (skip_interval (n:=5) (w:=0x8048080e04) (by decide +kernel))
private theorem s82793x0_1 : Sum (candidate 82793) 1 143 (-431) := checked (by decide +kernel)
private theorem p82793x0_1 : Sum (page 82793) 0 32 11074 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82793x1_2 : Sum (page 82793) 32 32 (-8922) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82793x2_3 : Sum (page 82793) 64 18 (-2578) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82793x1_3 : Sum (page 82793) 32 50 (-11500) := join (a:=32) (n:=32) (m:=18) (z:=(-8922)) (w:=(-2578)) p82793x1_2 p82793x2_3
private theorem p82793x0_3 : Sum (page 82793) 0 82 (-426) := join (a:=0) (n:=32) (m:=50) (z:=11074) (w:=(-11500)) p82793x0_1 p82793x1_3
private theorem r82793 : Mixed 82793 82794 := rect_one (certify (K:=143) (blocks:=82) (s:=(-431)) (t:=(-426)) (by decide +kernel) s82793x0_1 p82793x0_3 (by decide +kernel))
private theorem g82793 : Mixed 82794 82799 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s82799x0_1 : Sum (candidate 82799) 1 143 (-430) := checked (by decide +kernel)
private theorem p82799x0_1 : Sum (page 82799) 0 32 11080 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82799x1_2 : Sum (page 82799) 32 32 (-8915) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82799x2_3 : Sum (page 82799) 64 18 (-2592) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82799x1_3 : Sum (page 82799) 32 50 (-11507) := join (a:=32) (n:=32) (m:=18) (z:=(-8915)) (w:=(-2592)) p82799x1_2 p82799x2_3
private theorem p82799x0_3 : Sum (page 82799) 0 82 (-427) := join (a:=0) (n:=32) (m:=50) (z:=11080) (w:=(-11507)) p82799x0_1 p82799x1_3
private theorem r82799 : Mixed 82799 82800 := rect_one (certify (K:=143) (blocks:=82) (s:=(-430)) (t:=(-427)) (by decide +kernel) s82799x0_1 p82799x0_3 (by decide +kernel))
private theorem g82799 : Mixed 82800 82811 := from_sparse (skip_interval (n:=11) (w:=0x83608088080a04018083e10) (by decide +kernel))
private theorem s82811x0_1 : Sum (candidate 82811) 1 143 (-453) := checked (by decide +kernel)
private theorem p82811x0_1 : Sum (page 82811) 0 32 11091 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82811x1_2 : Sum (page 82811) 32 32 (-8899) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82811x2_3 : Sum (page 82811) 64 18 (-2596) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82811x1_3 : Sum (page 82811) 32 50 (-11495) := join (a:=32) (n:=32) (m:=18) (z:=(-8899)) (w:=(-2596)) p82811x1_2 p82811x2_3
private theorem p82811x0_3 : Sum (page 82811) 0 82 (-404) := join (a:=0) (n:=32) (m:=50) (z:=11091) (w:=(-11495)) p82811x0_1 p82811x1_3
private theorem r82811 : Mixed 82811 82812 := rect_one (certify (K:=143) (blocks:=82) (s:=(-453)) (t:=(-404)) (by decide +kernel) s82811x0_1 p82811x0_3 (by decide +kernel))
private theorem g82811 : Mixed 82812 82813 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s82813x0_1 : Sum (candidate 82813) 1 143 (-448) := checked (by decide +kernel)
private theorem p82813x0_1 : Sum (page 82813) 0 32 11102 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82813x1_2 : Sum (page 82813) 32 32 (-8907) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82813x2_3 : Sum (page 82813) 64 18 (-2604) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82813x1_3 : Sum (page 82813) 32 50 (-11511) := join (a:=32) (n:=32) (m:=18) (z:=(-8907)) (w:=(-2604)) p82813x1_2 p82813x2_3
private theorem p82813x0_3 : Sum (page 82813) 0 82 (-409) := join (a:=0) (n:=32) (m:=50) (z:=11102) (w:=(-11511)) p82813x0_1 p82813x1_3
private theorem r82813 : Mixed 82813 82814 := rect_one (certify (K:=143) (blocks:=82) (s:=(-448)) (t:=(-409)) (by decide +kernel) s82813x0_1 p82813x0_3 (by decide +kernel))
private theorem g82813 : Mixed 82814 82837 := from_sparse (skip_interval (n:=23) (w:=0x100a02018400e023881012020c8201a0201810160203a000602) (by decide +kernel))
private theorem s82837x0_1 : Sum (candidate 82837) 1 143 (-423) := checked (by decide +kernel)
private theorem p82837x0_1 : Sum (page 82837) 0 32 11080 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82837x1_2 : Sum (page 82837) 32 32 (-8911) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82837x2_3 : Sum (page 82837) 64 18 (-2603) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82837x1_3 : Sum (page 82837) 32 50 (-11514) := join (a:=32) (n:=32) (m:=18) (z:=(-8911)) (w:=(-2603)) p82837x1_2 p82837x2_3
private theorem p82837x0_3 : Sum (page 82837) 0 82 (-434) := join (a:=0) (n:=32) (m:=50) (z:=11080) (w:=(-11514)) p82837x0_1 p82837x1_3
private theorem r82837 : Mixed 82837 82838 := rect_one (certify (K:=143) (blocks:=82) (s:=(-423)) (t:=(-434)) (by decide +kernel) s82837x0_1 p82837x0_3 (by decide +kernel))
private theorem g82837 : Mixed 82838 82847 := from_sparse (skip_interval (n:=9) (w:=0x2048104a02058200602) (by decide +kernel))
private theorem s82847x0_1 : Sum (candidate 82847) 1 143 (-397) := checked (by decide +kernel)
private theorem p82847x0_1 : Sum (page 82847) 0 32 11063 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82847x1_2 : Sum (page 82847) 32 32 (-8919) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82847x2_3 : Sum (page 82847) 64 18 (-2604) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82847x1_3 : Sum (page 82847) 32 50 (-11523) := join (a:=32) (n:=32) (m:=18) (z:=(-8919)) (w:=(-2604)) p82847x1_2 p82847x2_3
private theorem p82847x0_3 : Sum (page 82847) 0 82 (-460) := join (a:=0) (n:=32) (m:=50) (z:=11063) (w:=(-11523)) p82847x0_1 p82847x1_3
private theorem r82847 : Mixed 82847 82848 := rect_one (certify (K:=143) (blocks:=82) (s:=(-397)) (t:=(-460)) (by decide +kernel) s82847x0_1 p82847x0_3 (by decide +kernel))
private theorem g82847 : Mixed 82848 82883 := from_sparse (skip_interval (n:=35) (w:=0x81240218096604018080e08278080604568080a10798085204188080608028083a04018081a20) (by decide +kernel))
private theorem s82883x0_1 : Sum (candidate 82883) 1 143 (-501) := checked (by decide +kernel)
private theorem p82883x0_1 : Sum (page 82883) 0 32 11135 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82883x1_2 : Sum (page 82883) 32 32 (-8842) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82883x2_3 : Sum (page 82883) 64 18 (-2649) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82883x1_3 : Sum (page 82883) 32 50 (-11491) := join (a:=32) (n:=32) (m:=18) (z:=(-8842)) (w:=(-2649)) p82883x1_2 p82883x2_3
private theorem p82883x0_3 : Sum (page 82883) 0 82 (-356) := join (a:=0) (n:=32) (m:=50) (z:=11135) (w:=(-11491)) p82883x0_1 p82883x1_3
private theorem r82883 : Mixed 82883 82884 := rect_one (certify (K:=143) (blocks:=82) (s:=(-501)) (t:=(-356)) (by decide +kernel) s82883x0_1 p82883x0_3 (by decide +kernel))
private theorem g82883 : Mixed 82884 82889 := from_sparse (skip_interval (n:=5) (w:=0x8018080a04) (by decide +kernel))
private theorem s82889x0_1 : Sum (candidate 82889) 1 143 (-526) := checked (by decide +kernel)
private theorem p82889x0_1 : Sum (page 82889) 0 32 11127 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82889x1_2 : Sum (page 82889) 32 32 (-8825) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82889x2_3 : Sum (page 82889) 64 18 (-2633) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82889x1_3 : Sum (page 82889) 32 50 (-11458) := join (a:=32) (n:=32) (m:=18) (z:=(-8825)) (w:=(-2633)) p82889x1_2 p82889x2_3
private theorem p82889x0_3 : Sum (page 82889) 0 82 (-331) := join (a:=0) (n:=32) (m:=50) (z:=11127) (w:=(-11458)) p82889x0_1 p82889x1_3
private theorem r82889 : Mixed 82889 82890 := rect_one (certify (K:=143) (blocks:=82) (s:=(-526)) (t:=(-331)) (by decide +kernel) s82889x0_1 p82889x0_3 (by decide +kernel))
private theorem g82889 : Mixed 82890 82891 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s82891x0_1 : Sum (candidate 82891) 1 143 (-510) := checked (by decide +kernel)
private theorem p82891x0_1 : Sum (page 82891) 0 32 11133 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82891x1_2 : Sum (page 82891) 32 32 (-8836) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82891x2_3 : Sum (page 82891) 64 18 (-2644) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82891x1_3 : Sum (page 82891) 32 50 (-11480) := join (a:=32) (n:=32) (m:=18) (z:=(-8836)) (w:=(-2644)) p82891x1_2 p82891x2_3
private theorem p82891x0_3 : Sum (page 82891) 0 82 (-347) := join (a:=0) (n:=32) (m:=50) (z:=11133) (w:=(-11480)) p82891x0_1 p82891x1_3
private theorem r82891 : Mixed 82891 82892 := rect_one (certify (K:=143) (blocks:=82) (s:=(-510)) (t:=(-347)) (by decide +kernel) s82891x0_1 p82891x0_3 (by decide +kernel))
private theorem g82891 : Mixed 82892 82903 := from_sparse (skip_interval (n:=11) (w:=0x80e04048082610028080604) (by decide +kernel))
private theorem s82903x0_1 : Sum (candidate 82903) 1 143 (-511) := checked (by decide +kernel)
private theorem p82903x0_1 : Sum (page 82903) 0 32 11128 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82903x1_2 : Sum (page 82903) 32 32 (-8855) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82903x2_3 : Sum (page 82903) 64 18 (-2619) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82903x1_3 : Sum (page 82903) 32 50 (-11474) := join (a:=32) (n:=32) (m:=18) (z:=(-8855)) (w:=(-2619)) p82903x1_2 p82903x2_3
private theorem p82903x0_3 : Sum (page 82903) 0 82 (-346) := join (a:=0) (n:=32) (m:=50) (z:=11128) (w:=(-11474)) p82903x0_1 p82903x1_3
private theorem r82903 : Mixed 82903 82904 := rect_one (certify (K:=143) (blocks:=82) (s:=(-511)) (t:=(-346)) (by decide +kernel) s82903x0_1 p82903x0_3 (by decide +kernel))
private theorem g82903 : Mixed 82904 82913 := from_sparse (skip_interval (n:=9) (w:=0x20018082204058080608) (by decide +kernel))
private theorem s82913x0_1 : Sum (candidate 82913) 1 143 (-520) := checked (by decide +kernel)
private theorem p82913x0_1 : Sum (page 82913) 0 32 11152 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82913x1_2 : Sum (page 82913) 32 32 (-8872) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82913x2_3 : Sum (page 82913) 64 18 (-2617) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82913x1_3 : Sum (page 82913) 32 50 (-11489) := join (a:=32) (n:=32) (m:=18) (z:=(-8872)) (w:=(-2617)) p82913x1_2 p82913x2_3
private theorem p82913x0_3 : Sum (page 82913) 0 82 (-337) := join (a:=0) (n:=32) (m:=50) (z:=11152) (w:=(-11489)) p82913x0_1 p82913x1_3
private theorem r82913 : Mixed 82913 82914 := rect_one (certify (K:=143) (blocks:=82) (s:=(-520)) (t:=(-337)) (by decide +kernel) s82913x0_1 p82913x0_3 (by decide +kernel))
private theorem g82913 : Mixed 82914 82939 := from_sparse (skip_interval (n:=25) (w:=0x262820120277810fe02018401a020c81006023282236020d8100a02) (by decide +kernel))
private theorem s82939x0_1 : Sum (candidate 82939) 1 143 (-411) := checked (by decide +kernel)
private theorem p82939x0_1 : Sum (page 82939) 0 32 11085 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82939x1_2 : Sum (page 82939) 32 32 (-8906) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82939x2_3 : Sum (page 82939) 64 18 (-2625) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82939x1_3 : Sum (page 82939) 32 50 (-11531) := join (a:=32) (n:=32) (m:=18) (z:=(-8906)) (w:=(-2625)) p82939x1_2 p82939x2_3
private theorem p82939x0_3 : Sum (page 82939) 0 82 (-446) := join (a:=0) (n:=32) (m:=50) (z:=11085) (w:=(-11531)) p82939x0_1 p82939x1_3
private theorem r82939 : Mixed 82939 82940 := rect_one (certify (K:=143) (blocks:=82) (s:=(-411)) (t:=(-446)) (by decide +kernel) s82939x0_1 p82939x0_3 (by decide +kernel))
private theorem g82939 : Mixed 82940 82963 := from_sparse (skip_interval (n:=23) (w:=0x82e1001808620402808120805808da04018080a51038080604) (by decide +kernel))
private theorem s82963x0_1 : Sum (candidate 82963) 1 143 (-357) := checked (by decide +kernel)
private theorem p82963x0_1 : Sum (page 82963) 0 32 11049 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82963x1_2 : Sum (page 82963) 32 32 (-8979) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82963x2_3 : Sum (page 82963) 64 18 (-2570) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82963x1_3 : Sum (page 82963) 32 50 (-11549) := join (a:=32) (n:=32) (m:=18) (z:=(-8979)) (w:=(-2570)) p82963x1_2 p82963x2_3
private theorem p82963x0_3 : Sum (page 82963) 0 82 (-500) := join (a:=0) (n:=32) (m:=50) (z:=11049) (w:=(-11549)) p82963x0_1 p82963x1_3
private theorem r82963 : Mixed 82963 82964 := rect_one (certify (K:=143) (blocks:=82) (s:=(-357)) (t:=(-500)) (by decide +kernel) s82963x0_1 p82963x0_3 (by decide +kernel))
private theorem g82963 : Mixed 82964 82981 := from_sparse (skip_interval (n:=17) (w:=0x45480806200c80816040d8083a08518080604) (by decide +kernel))
private theorem s82981x0_1 : Sum (candidate 82981) 1 143 (-355) := checked (by decide +kernel)
private theorem p82981x0_1 : Sum (page 82981) 0 32 11095 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82981x1_2 : Sum (page 82981) 32 32 (-9038) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82981x2_3 : Sum (page 82981) 64 18 (-2559) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p82981x1_3 : Sum (page 82981) 32 50 (-11597) := join (a:=32) (n:=32) (m:=18) (z:=(-9038)) (w:=(-2559)) p82981x1_2 p82981x2_3
private theorem p82981x0_3 : Sum (page 82981) 0 82 (-502) := join (a:=0) (n:=32) (m:=50) (z:=11095) (w:=(-11597)) p82981x0_1 p82981x1_3
private theorem r82981 : Mixed 82981 82982 := rect_one (certify (K:=143) (blocks:=82) (s:=(-355)) (t:=(-502)) (by decide +kernel) s82981x0_1 p82981x0_3 (by decide +kernel))
private theorem g82981 : Mixed 82982 82997 := from_sparse (skip_interval (n:=15) (w:=0x1006024a8404a02048103e02028200602) (by decide +kernel))
private theorem h0_1 : Mixed 82457 82458 := r82457
private theorem h1_2 : Mixed 82458 82463 := g82457
private theorem h2_3 : Mixed 82463 82464 := r82463
private theorem h1_3 : Mixed 82458 82464 := mixed_join (b:=82463) h1_2 h2_3
private theorem h0_3 : Mixed 82457 82464 := mixed_join (b:=82458) h0_1 h1_3
private theorem h3_4 : Mixed 82464 82469 := g82463
private theorem h4_5 : Mixed 82469 82470 := r82469
private theorem h5_6 : Mixed 82470 82471 := g82469
private theorem h4_6 : Mixed 82469 82471 := mixed_join (b:=82470) h4_5 h5_6
private theorem h3_6 : Mixed 82464 82471 := mixed_join (b:=82469) h3_4 h4_6
private theorem h0_6 : Mixed 82457 82471 := mixed_join (b:=82464) h0_3 h3_6
private theorem h6_7 : Mixed 82471 82472 := r82471
private theorem h7_8 : Mixed 82472 82483 := g82471
private theorem h8_9 : Mixed 82483 82484 := r82483
private theorem h7_9 : Mixed 82472 82484 := mixed_join (b:=82483) h7_8 h8_9
private theorem h6_9 : Mixed 82471 82484 := mixed_join (b:=82472) h6_7 h7_9
private theorem h9_10 : Mixed 82484 82487 := g82483
private theorem h10_11 : Mixed 82487 82488 := r82487
private theorem h11_12 : Mixed 82488 82493 := g82487
private theorem h10_12 : Mixed 82487 82493 := mixed_join (b:=82488) h10_11 h11_12
private theorem h9_12 : Mixed 82484 82493 := mixed_join (b:=82487) h9_10 h10_12
private theorem h6_12 : Mixed 82471 82493 := mixed_join (b:=82484) h6_9 h9_12
private theorem h0_12 : Mixed 82457 82493 := mixed_join (b:=82471) h0_6 h6_12
private theorem h12_13 : Mixed 82493 82494 := r82493
private theorem h13_14 : Mixed 82494 82499 := g82493
private theorem h14_15 : Mixed 82499 82500 := r82499
private theorem h13_15 : Mixed 82494 82500 := mixed_join (b:=82499) h13_14 h14_15
private theorem h12_15 : Mixed 82493 82500 := mixed_join (b:=82494) h12_13 h13_15
private theorem h15_16 : Mixed 82500 82507 := g82499
private theorem h16_17 : Mixed 82507 82508 := r82507
private theorem h17_18 : Mixed 82508 82529 := g82507
private theorem h16_18 : Mixed 82507 82529 := mixed_join (b:=82508) h16_17 h17_18
private theorem h15_18 : Mixed 82500 82529 := mixed_join (b:=82507) h15_16 h16_18
private theorem h12_18 : Mixed 82493 82529 := mixed_join (b:=82500) h12_15 h15_18
private theorem h18_19 : Mixed 82529 82530 := r82529
private theorem h19_20 : Mixed 82530 82531 := g82529
private theorem h20_21 : Mixed 82531 82532 := r82531
private theorem h19_21 : Mixed 82530 82532 := mixed_join (b:=82531) h19_20 h20_21
private theorem h18_21 : Mixed 82529 82532 := mixed_join (b:=82530) h18_19 h19_21
private theorem h21_22 : Mixed 82532 82549 := g82531
private theorem h22_23 : Mixed 82549 82550 := r82549
private theorem h23_24 : Mixed 82550 82559 := g82549
private theorem h22_24 : Mixed 82549 82559 := mixed_join (b:=82550) h22_23 h23_24
private theorem h21_24 : Mixed 82532 82559 := mixed_join (b:=82549) h21_22 h22_24
private theorem h18_24 : Mixed 82529 82559 := mixed_join (b:=82532) h18_21 h21_24
private theorem h12_24 : Mixed 82493 82559 := mixed_join (b:=82529) h12_18 h18_24
private theorem h0_24 : Mixed 82457 82559 := mixed_join (b:=82493) h0_12 h12_24
private theorem h24_25 : Mixed 82559 82560 := r82559
private theorem h25_26 : Mixed 82560 82561 := g82559
private theorem h26_27 : Mixed 82561 82562 := r82561
private theorem h25_27 : Mixed 82560 82562 := mixed_join (b:=82561) h25_26 h26_27
private theorem h24_27 : Mixed 82559 82562 := mixed_join (b:=82560) h24_25 h25_27
private theorem h27_28 : Mixed 82562 82567 := g82561
private theorem h28_29 : Mixed 82567 82568 := r82567
private theorem h29_30 : Mixed 82568 82571 := g82567
private theorem h28_30 : Mixed 82567 82571 := mixed_join (b:=82568) h28_29 h29_30
private theorem h27_30 : Mixed 82562 82571 := mixed_join (b:=82567) h27_28 h28_30
private theorem h24_30 : Mixed 82559 82571 := mixed_join (b:=82562) h24_27 h27_30
private theorem h30_31 : Mixed 82571 82572 := r82571
private theorem h31_32 : Mixed 82572 82591 := g82571
private theorem h32_33 : Mixed 82591 82592 := r82591
private theorem h31_33 : Mixed 82572 82592 := mixed_join (b:=82591) h31_32 h32_33
private theorem h30_33 : Mixed 82571 82592 := mixed_join (b:=82572) h30_31 h31_33
private theorem h33_34 : Mixed 82592 82601 := g82591
private theorem h34_35 : Mixed 82601 82602 := r82601
private theorem h35_36 : Mixed 82602 82609 := g82601
private theorem h34_36 : Mixed 82601 82609 := mixed_join (b:=82602) h34_35 h35_36
private theorem h33_36 : Mixed 82592 82609 := mixed_join (b:=82601) h33_34 h34_36
private theorem h30_36 : Mixed 82571 82609 := mixed_join (b:=82592) h30_33 h33_36
private theorem h24_36 : Mixed 82559 82609 := mixed_join (b:=82571) h24_30 h30_36
private theorem h36_37 : Mixed 82609 82610 := r82609
private theorem h37_38 : Mixed 82610 82613 := g82609
private theorem h38_39 : Mixed 82613 82614 := r82613
private theorem h37_39 : Mixed 82610 82614 := mixed_join (b:=82613) h37_38 h38_39
private theorem h36_39 : Mixed 82609 82614 := mixed_join (b:=82610) h36_37 h37_39
private theorem h39_40 : Mixed 82614 82619 := g82613
private theorem h40_41 : Mixed 82619 82620 := r82619
private theorem h41_42 : Mixed 82620 82633 := g82619
private theorem h40_42 : Mixed 82619 82633 := mixed_join (b:=82620) h40_41 h41_42
private theorem h39_42 : Mixed 82614 82633 := mixed_join (b:=82619) h39_40 h40_42
private theorem h36_42 : Mixed 82609 82633 := mixed_join (b:=82614) h36_39 h39_42
private theorem h42_43 : Mixed 82633 82634 := r82633
private theorem h43_44 : Mixed 82634 82651 := g82633
private theorem h44_45 : Mixed 82651 82652 := r82651
private theorem h43_45 : Mixed 82634 82652 := mixed_join (b:=82651) h43_44 h44_45
private theorem h42_45 : Mixed 82633 82652 := mixed_join (b:=82634) h42_43 h43_45
private theorem h45_46 : Mixed 82652 82657 := g82651
private theorem h46_47 : Mixed 82657 82658 := r82657
private theorem h47_48 : Mixed 82658 82699 := g82657
private theorem h46_48 : Mixed 82657 82699 := mixed_join (b:=82658) h46_47 h47_48
private theorem h45_48 : Mixed 82652 82699 := mixed_join (b:=82657) h45_46 h46_48
private theorem h42_48 : Mixed 82633 82699 := mixed_join (b:=82652) h42_45 h45_48
private theorem h36_48 : Mixed 82609 82699 := mixed_join (b:=82633) h36_42 h42_48
private theorem h24_48 : Mixed 82559 82699 := mixed_join (b:=82609) h24_36 h36_48
private theorem h0_48 : Mixed 82457 82699 := mixed_join (b:=82559) h0_24 h24_48
private theorem h48_49 : Mixed 82699 82700 := r82699
private theorem h49_50 : Mixed 82700 82721 := g82699
private theorem h50_51 : Mixed 82721 82722 := r82721
private theorem h49_51 : Mixed 82700 82722 := mixed_join (b:=82721) h49_50 h50_51
private theorem h48_51 : Mixed 82699 82722 := mixed_join (b:=82700) h48_49 h49_51
private theorem h51_52 : Mixed 82722 82723 := g82721
private theorem h52_53 : Mixed 82723 82724 := r82723
private theorem h53_54 : Mixed 82724 82727 := g82723
private theorem h52_54 : Mixed 82723 82727 := mixed_join (b:=82724) h52_53 h53_54
private theorem h51_54 : Mixed 82722 82727 := mixed_join (b:=82723) h51_52 h52_54
private theorem h48_54 : Mixed 82699 82727 := mixed_join (b:=82722) h48_51 h51_54
private theorem h54_55 : Mixed 82727 82728 := r82727
private theorem h55_56 : Mixed 82728 82729 := g82727
private theorem h56_57 : Mixed 82729 82730 := r82729
private theorem h55_57 : Mixed 82728 82730 := mixed_join (b:=82729) h55_56 h56_57
private theorem h54_57 : Mixed 82727 82730 := mixed_join (b:=82728) h54_55 h55_57
private theorem h57_58 : Mixed 82730 82757 := g82729
private theorem h58_59 : Mixed 82757 82758 := r82757
private theorem h59_60 : Mixed 82758 82759 := g82757
private theorem h58_60 : Mixed 82757 82759 := mixed_join (b:=82758) h58_59 h59_60
private theorem h57_60 : Mixed 82730 82759 := mixed_join (b:=82757) h57_58 h58_60
private theorem h54_60 : Mixed 82727 82759 := mixed_join (b:=82730) h54_57 h57_60
private theorem h48_60 : Mixed 82699 82759 := mixed_join (b:=82727) h48_54 h54_60
private theorem h60_61 : Mixed 82759 82760 := r82759
private theorem h61_62 : Mixed 82760 82763 := g82759
private theorem h62_63 : Mixed 82763 82764 := r82763
private theorem h61_63 : Mixed 82760 82764 := mixed_join (b:=82763) h61_62 h62_63
private theorem h60_63 : Mixed 82759 82764 := mixed_join (b:=82760) h60_61 h61_63
private theorem h63_64 : Mixed 82764 82781 := g82763
private theorem h64_65 : Mixed 82781 82782 := r82781
private theorem h65_66 : Mixed 82782 82787 := g82781
private theorem h64_66 : Mixed 82781 82787 := mixed_join (b:=82782) h64_65 h65_66
private theorem h63_66 : Mixed 82764 82787 := mixed_join (b:=82781) h63_64 h64_66
private theorem h60_66 : Mixed 82759 82787 := mixed_join (b:=82764) h60_63 h63_66
private theorem h66_67 : Mixed 82787 82788 := r82787
private theorem h67_68 : Mixed 82788 82793 := g82787
private theorem h68_69 : Mixed 82793 82794 := r82793
private theorem h67_69 : Mixed 82788 82794 := mixed_join (b:=82793) h67_68 h68_69
private theorem h66_69 : Mixed 82787 82794 := mixed_join (b:=82788) h66_67 h67_69
private theorem h69_70 : Mixed 82794 82799 := g82793
private theorem h70_71 : Mixed 82799 82800 := r82799
private theorem h71_72 : Mixed 82800 82811 := g82799
private theorem h70_72 : Mixed 82799 82811 := mixed_join (b:=82800) h70_71 h71_72
private theorem h69_72 : Mixed 82794 82811 := mixed_join (b:=82799) h69_70 h70_72
private theorem h66_72 : Mixed 82787 82811 := mixed_join (b:=82794) h66_69 h69_72
private theorem h60_72 : Mixed 82759 82811 := mixed_join (b:=82787) h60_66 h66_72
private theorem h48_72 : Mixed 82699 82811 := mixed_join (b:=82759) h48_60 h60_72
private theorem h72_73 : Mixed 82811 82812 := r82811
private theorem h73_74 : Mixed 82812 82813 := g82811
private theorem h74_75 : Mixed 82813 82814 := r82813
private theorem h73_75 : Mixed 82812 82814 := mixed_join (b:=82813) h73_74 h74_75
private theorem h72_75 : Mixed 82811 82814 := mixed_join (b:=82812) h72_73 h73_75
private theorem h75_76 : Mixed 82814 82837 := g82813
private theorem h76_77 : Mixed 82837 82838 := r82837
private theorem h77_78 : Mixed 82838 82847 := g82837
private theorem h76_78 : Mixed 82837 82847 := mixed_join (b:=82838) h76_77 h77_78
private theorem h75_78 : Mixed 82814 82847 := mixed_join (b:=82837) h75_76 h76_78
private theorem h72_78 : Mixed 82811 82847 := mixed_join (b:=82814) h72_75 h75_78
private theorem h78_79 : Mixed 82847 82848 := r82847
private theorem h79_80 : Mixed 82848 82883 := g82847
private theorem h80_81 : Mixed 82883 82884 := r82883
private theorem h79_81 : Mixed 82848 82884 := mixed_join (b:=82883) h79_80 h80_81
private theorem h78_81 : Mixed 82847 82884 := mixed_join (b:=82848) h78_79 h79_81
private theorem h81_82 : Mixed 82884 82889 := g82883
private theorem h82_83 : Mixed 82889 82890 := r82889
private theorem h83_84 : Mixed 82890 82891 := g82889
private theorem h82_84 : Mixed 82889 82891 := mixed_join (b:=82890) h82_83 h83_84
private theorem h81_84 : Mixed 82884 82891 := mixed_join (b:=82889) h81_82 h82_84
private theorem h78_84 : Mixed 82847 82891 := mixed_join (b:=82884) h78_81 h81_84
private theorem h72_84 : Mixed 82811 82891 := mixed_join (b:=82847) h72_78 h78_84
private theorem h84_85 : Mixed 82891 82892 := r82891
private theorem h85_86 : Mixed 82892 82903 := g82891
private theorem h86_87 : Mixed 82903 82904 := r82903
private theorem h85_87 : Mixed 82892 82904 := mixed_join (b:=82903) h85_86 h86_87
private theorem h84_87 : Mixed 82891 82904 := mixed_join (b:=82892) h84_85 h85_87
private theorem h87_88 : Mixed 82904 82913 := g82903
private theorem h88_89 : Mixed 82913 82914 := r82913
private theorem h89_90 : Mixed 82914 82939 := g82913
private theorem h88_90 : Mixed 82913 82939 := mixed_join (b:=82914) h88_89 h89_90
private theorem h87_90 : Mixed 82904 82939 := mixed_join (b:=82913) h87_88 h88_90
private theorem h84_90 : Mixed 82891 82939 := mixed_join (b:=82904) h84_87 h87_90
private theorem h90_91 : Mixed 82939 82940 := r82939
private theorem h91_92 : Mixed 82940 82963 := g82939
private theorem h92_93 : Mixed 82963 82964 := r82963
private theorem h91_93 : Mixed 82940 82964 := mixed_join (b:=82963) h91_92 h92_93
private theorem h90_93 : Mixed 82939 82964 := mixed_join (b:=82940) h90_91 h91_93
private theorem h93_94 : Mixed 82964 82981 := g82963
private theorem h94_95 : Mixed 82981 82982 := r82981
private theorem h95_96 : Mixed 82982 82997 := g82981
private theorem h94_96 : Mixed 82981 82997 := mixed_join (b:=82982) h94_95 h95_96
private theorem h93_96 : Mixed 82964 82997 := mixed_join (b:=82981) h93_94 h94_96
private theorem h90_96 : Mixed 82939 82997 := mixed_join (b:=82964) h90_93 h93_96
private theorem h84_96 : Mixed 82891 82997 := mixed_join (b:=82939) h84_90 h90_96
private theorem h72_96 : Mixed 82811 82997 := mixed_join (b:=82891) h72_84 h84_96
private theorem h48_96 : Mixed 82699 82997 := mixed_join (b:=82811) h48_72 h72_96
private theorem h0_96 : Mixed 82457 82997 := mixed_join (b:=82699) h0_48 h48_96
public theorem rows : Mixed 82457 82997 := h0_96
end ButheNumeric.Rect.RectGroup170
