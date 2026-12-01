import Power10Common
import Power10Block01_L0_16
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part3424 : Covered 1795162118 1799356422 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3424
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3432 : Covered 1799356422 1803550726 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3432
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3440 : Covered 1803550726 1807745030 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3440
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3448 : Covered 1807745030 1811939334 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3448
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3456 : Covered 1811939334 1816133638 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3456
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3464 : Covered 1816133638 1820327942 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3464
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3472 : Covered 1820327942 1824522246 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3472
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3480 : Covered 1824522246 1828716550 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3480
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
