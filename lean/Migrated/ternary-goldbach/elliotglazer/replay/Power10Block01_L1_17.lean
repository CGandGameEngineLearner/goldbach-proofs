import Power10Common
import Power10Block01_L0_17
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part3488 : Covered 1828716550 1832910854 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3488
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3496 : Covered 1832910854 1837105158 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3496
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3504 : Covered 1837105158 1841299462 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3504
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3512 : Covered 1841299462 1845493766 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3512
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3520 : Covered 1845493766 1849688070 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3520
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3528 : Covered 1849688070 1853882374 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3528
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3536 : Covered 1853882374 1858076678 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3536
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3544 : Covered 1858076678 1862270982 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3544
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
