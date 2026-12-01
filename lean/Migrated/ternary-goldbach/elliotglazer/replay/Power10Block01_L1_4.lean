import Power10Common
import Power10Block01_L0_4
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part2656 : Covered 1392508934 1396703238 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2656
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2664 : Covered 1396703238 1400897542 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2664
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2672 : Covered 1400897542 1405091846 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2672
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2680 : Covered 1405091846 1409286150 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2680
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2688 : Covered 1409286150 1413480454 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2688
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2696 : Covered 1413480454 1417674758 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2696
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2704 : Covered 1417674758 1421869062 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2704
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2712 : Covered 1421869062 1426063366 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2712
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
