import Power10Common
import Power10Block06_L0_17
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part15488 : Covered 8120172550 8124366854 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15488
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15496 : Covered 8124366854 8128561158 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15496
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15504 : Covered 8128561158 8132755462 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15504
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15512 : Covered 8132755462 8136949766 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15512
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15520 : Covered 8136949766 8141144070 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15520
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15528 : Covered 8141144070 8145338374 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15528
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15536 : Covered 8145338374 8149532678 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15536
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15544 : Covered 8149532678 8153726982 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15544
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
