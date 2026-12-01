import Power10Common
import Power10Block03_L0_4
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part7456 : Covered 3909091334 3913285638 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7456
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7464 : Covered 3913285638 3917479942 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7464
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7472 : Covered 3917479942 3921674246 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7472
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7480 : Covered 3921674246 3925868550 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7480
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7488 : Covered 3925868550 3930062854 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7488
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7496 : Covered 3930062854 3934257158 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7496
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7504 : Covered 3934257158 3938451462 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7504
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7512 : Covered 3938451462 3942645766 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7512
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
