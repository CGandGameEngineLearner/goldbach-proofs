import Power10Common
import Power10Block01_L0_20
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part3680 : Covered 1929379846 1933574150 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3680
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3688 : Covered 1933574150 1937768454 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3688
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3696 : Covered 1937768454 1941962758 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3696
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3704 : Covered 1941962758 1946157062 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3704
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3712 : Covered 1946157062 1950351366 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3712
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3720 : Covered 1950351366 1954545670 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3720
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3728 : Covered 1954545670 1958739974 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3728
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3736 : Covered 1958739974 1962934278 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3736
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
