import Power10Common
import Power10Block06_L0_0
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part14400 : Covered 7549747206 7553941510 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14400
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14408 : Covered 7553941510 7558135814 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14408
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14416 : Covered 7558135814 7562330118 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14416
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14424 : Covered 7562330118 7566524422 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14424
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14432 : Covered 7566524422 7570718726 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14432
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14440 : Covered 7570718726 7574913030 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14440
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14448 : Covered 7574913030 7579107334 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14448
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14456 : Covered 7579107334 7583301638 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14456
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
