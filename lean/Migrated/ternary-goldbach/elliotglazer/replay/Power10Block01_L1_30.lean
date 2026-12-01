import Power10Common
import Power10Block01_L0_30
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part4320 : Covered 2264924166 2269118470 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4320
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4328 : Covered 2269118470 2273312774 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4328
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4336 : Covered 2273312774 2277507078 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4336
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4344 : Covered 2277507078 2281701382 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4344
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4352 : Covered 2281701382 2285895686 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4352
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4360 : Covered 2285895686 2290089990 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4360
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4368 : Covered 2290089990 2294284294 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4368
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4376 : Covered 2294284294 2298478598 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4376
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
