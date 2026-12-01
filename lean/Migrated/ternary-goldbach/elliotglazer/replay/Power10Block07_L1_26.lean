import Power10Common
import Power10Block07_L0_26
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part18464 : Covered 9680453638 9684647942 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18464
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18472 : Covered 9684647942 9688842246 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18472
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18480 : Covered 9688842246 9693036550 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18480
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18488 : Covered 9693036550 9697230854 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18488
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18496 : Covered 9697230854 9701425158 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18496
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18504 : Covered 9701425158 9705619462 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18504
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18512 : Covered 9705619462 9709813766 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18512
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18520 : Covered 9709813766 9714008070 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18520
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
