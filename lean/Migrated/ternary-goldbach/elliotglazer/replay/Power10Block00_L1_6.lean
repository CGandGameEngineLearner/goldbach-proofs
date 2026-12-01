import Power10Common
import Power10Block00_L0_6
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part384 : Covered 201326598 205520902 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows384
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part392 : Covered 205520902 209715206 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows392
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part400 : Covered 209715206 213909510 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows400
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part408 : Covered 213909510 218103814 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows408
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part416 : Covered 218103814 222298118 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows416
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part424 : Covered 222298118 226492422 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows424
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part432 : Covered 226492422 230686726 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows432
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part440 : Covered 230686726 234881030 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows440
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
