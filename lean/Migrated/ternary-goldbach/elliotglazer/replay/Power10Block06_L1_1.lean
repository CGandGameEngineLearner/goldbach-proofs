import Power10Common
import Power10Block06_L0_1
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part14464 : Covered 7583301638 7587495942 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14464
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14472 : Covered 7587495942 7591690246 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14472
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14480 : Covered 7591690246 7595884550 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14480
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14488 : Covered 7595884550 7600078854 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14488
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14496 : Covered 7600078854 7604273158 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14496
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14504 : Covered 7604273158 7608467462 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14504
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14512 : Covered 7608467462 7612661766 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14512
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14520 : Covered 7612661766 7616856070 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14520
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
