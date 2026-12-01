import Power10Common
import Power10Block06_L0_16
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part15424 : Covered 8086618118 8090812422 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15424
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15432 : Covered 8090812422 8095006726 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15432
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15440 : Covered 8095006726 8099201030 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15440
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15448 : Covered 8099201030 8103395334 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15448
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15456 : Covered 8103395334 8107589638 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15456
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15464 : Covered 8107589638 8111783942 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15464
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15472 : Covered 8111783942 8115978246 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15472
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15480 : Covered 8115978246 8120172550 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15480
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
