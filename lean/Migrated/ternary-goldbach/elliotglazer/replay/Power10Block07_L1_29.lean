import Power10Common
import Power10Block07_L0_29
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part18656 : Covered 9781116934 9785311238 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18656
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18664 : Covered 9785311238 9789505542 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18664
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18672 : Covered 9789505542 9793699846 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18672
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18680 : Covered 9793699846 9797894150 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18680
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18688 : Covered 9797894150 9802088454 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18688
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18696 : Covered 9802088454 9806282758 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18696
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18704 : Covered 9806282758 9810477062 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18704
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18712 : Covered 9810477062 9814671366 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18712
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
