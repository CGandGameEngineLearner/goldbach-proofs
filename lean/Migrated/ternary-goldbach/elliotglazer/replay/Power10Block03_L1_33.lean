import Power10Common
import Power10Block03_L0_33
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part9312 : Covered 4882169862 4886364166 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9312
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9320 : Covered 4886364166 4890558470 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9320
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9328 : Covered 4890558470 4894752774 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9328
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9336 : Covered 4894752774 4898947078 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9336
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9344 : Covered 4898947078 4903141382 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9344
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9352 : Covered 4903141382 4907335686 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9352
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9360 : Covered 4907335686 4911529990 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9360
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9368 : Covered 4911529990 4915724294 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9368
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
