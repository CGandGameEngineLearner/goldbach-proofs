import Power10Common
import Power10Block05_L0_23
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part13472 : Covered 7063207942 7067402246 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13472
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13480 : Covered 7067402246 7071596550 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13480
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13488 : Covered 7071596550 7075790854 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13488
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13496 : Covered 7075790854 7079985158 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13496
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13504 : Covered 7079985158 7084179462 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13504
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13512 : Covered 7084179462 7088373766 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13512
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13520 : Covered 7088373766 7092568070 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13520
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13528 : Covered 7092568070 7096762374 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13528
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
