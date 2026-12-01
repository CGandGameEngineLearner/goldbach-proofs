import Power10Common
import Power10Block05_L0_7
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part12448 : Covered 6526337030 6530531334 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12448
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12456 : Covered 6530531334 6534725638 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12456
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12464 : Covered 6534725638 6538919942 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12464
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12472 : Covered 6538919942 6543114246 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12472
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12480 : Covered 6543114246 6547308550 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12480
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12488 : Covered 6547308550 6551502854 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12488
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12496 : Covered 6551502854 6555697158 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12496
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12504 : Covered 6555697158 6559891462 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12504
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
