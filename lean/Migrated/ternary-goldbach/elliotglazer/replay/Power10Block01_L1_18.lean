import Power10Common
import Power10Block01_L0_18
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part3552 : Covered 1862270982 1866465286 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3552
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3560 : Covered 1866465286 1870659590 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3560
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3568 : Covered 1870659590 1874853894 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3568
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3576 : Covered 1874853894 1879048198 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3576
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3584 : Covered 1879048198 1883242502 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3584
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3592 : Covered 1883242502 1887436806 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3592
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3600 : Covered 1887436806 1891631110 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3600
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3608 : Covered 1891631110 1895825414 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3608
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
