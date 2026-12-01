import Power10Common
import Power10Block01_L0_14
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part3296 : Covered 1728053254 1732247558 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3296
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3304 : Covered 1732247558 1736441862 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3304
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3312 : Covered 1736441862 1740636166 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3312
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3320 : Covered 1740636166 1744830470 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3320
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3328 : Covered 1744830470 1749024774 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3328
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3336 : Covered 1749024774 1753219078 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3336
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3344 : Covered 1753219078 1757413382 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3344
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3352 : Covered 1757413382 1761607686 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3352
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
