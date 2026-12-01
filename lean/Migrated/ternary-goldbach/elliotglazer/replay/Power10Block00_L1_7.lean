import Power10Common
import Power10Block00_L0_7
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part448 : Covered 234881030 239075334 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows448
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part456 : Covered 239075334 243269638 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows456
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part464 : Covered 243269638 247463942 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows464
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part472 : Covered 247463942 251658246 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows472
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part480 : Covered 251658246 255852550 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows480
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part488 : Covered 255852550 260046854 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows488
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part496 : Covered 260046854 264241158 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows496
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part504 : Covered 264241158 268435462 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows504
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
