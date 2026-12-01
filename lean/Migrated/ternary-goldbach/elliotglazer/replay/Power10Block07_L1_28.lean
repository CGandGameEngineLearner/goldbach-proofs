import Power10Common
import Power10Block07_L0_28
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part18592 : Covered 9747562502 9751756806 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18592
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18600 : Covered 9751756806 9755951110 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18600
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18608 : Covered 9755951110 9760145414 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18608
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18616 : Covered 9760145414 9764339718 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18616
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18624 : Covered 9764339718 9768534022 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18624
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18632 : Covered 9768534022 9772728326 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18632
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18640 : Covered 9772728326 9776922630 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18640
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18648 : Covered 9776922630 9781116934 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18648
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
