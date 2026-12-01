import Power10Common
import Power10Block01_L0_15
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part3360 : Covered 1761607686 1765801990 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3360
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3368 : Covered 1765801990 1769996294 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3368
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3376 : Covered 1769996294 1774190598 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3376
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3384 : Covered 1774190598 1778384902 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3384
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3392 : Covered 1778384902 1782579206 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3392
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3400 : Covered 1782579206 1786773510 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3400
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3408 : Covered 1786773510 1790967814 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3408
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3416 : Covered 1790967814 1795162118 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3416
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
