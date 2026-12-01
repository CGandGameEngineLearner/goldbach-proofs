import Power10Common
import Power10Block01_L0_35
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part4640 : Covered 2432696326 2436890630 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4640
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4648 : Covered 2436890630 2441084934 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4648
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4656 : Covered 2441084934 2445279238 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4656
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4664 : Covered 2445279238 2449473542 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4664
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4672 : Covered 2449473542 2453667846 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4672
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4680 : Covered 2453667846 2457862150 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4680
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4688 : Covered 2457862150 2462056454 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4688
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4696 : Covered 2462056454 2466250758 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4696
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
