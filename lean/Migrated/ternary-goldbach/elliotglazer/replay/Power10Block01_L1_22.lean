import Power10Common
import Power10Block01_L0_22
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part3808 : Covered 1996488710 2000683014 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3808
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3816 : Covered 2000683014 2004877318 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3816
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3824 : Covered 2004877318 2009071622 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3824
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3832 : Covered 2009071622 2013265926 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3832
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3840 : Covered 2013265926 2017460230 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3840
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3848 : Covered 2017460230 2021654534 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3848
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3856 : Covered 2021654534 2025848838 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3856
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3864 : Covered 2025848838 2030043142 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3864
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
