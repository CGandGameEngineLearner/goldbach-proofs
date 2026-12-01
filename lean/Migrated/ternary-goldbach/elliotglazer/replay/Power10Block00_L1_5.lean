import Power10Common
import Power10Block00_L0_5
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part320 : Covered 167772166 171966470 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows320
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part328 : Covered 171966470 176160774 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows328
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part336 : Covered 176160774 180355078 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows336
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part344 : Covered 180355078 184549382 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows344
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part352 : Covered 184549382 188743686 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows352
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part360 : Covered 188743686 192937990 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows360
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part368 : Covered 192937990 197132294 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows368
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part376 : Covered 197132294 201326598 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows376
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
